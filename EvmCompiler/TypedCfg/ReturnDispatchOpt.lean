import EvmCompiler.TypedCfg.MetadataStrip
import EvmCompiler.TypedCfg.ShuffleCanonChainRuntime
import EvmCompiler.TypedCfg.VirtualStackTracePreservation
import EvmCompiler.TypedCfg.BlockReorderCanon

/-!
# Internal Function Return-Dispatch Specialization (`N = 1` and `N = 2`)

In Solidus's `TypedCfg`, every internal procedure returns through a single
`Terminator.returnDispatch retc sites` block `rb`.  Lowering `.returnDispatch`
to assembly emits a `liftBuriedToTop retc` prefix followed by `N` `DUP1; PUSH
tok; EQ; JUMPI case_i` tests, `INVALID`, and `N` `JUMPDEST; POP; JUMP target_i`
case stubs (`16 + retc` bytes for `N = 1`, `29 + retc` bytes for `N = 2`).
Across the 40-contract corpus, 68% of internal functions have `N = 1` or `N = 2`
call sites.

This module implements a certified `TypedCfg → TypedCfg` specialization pass:
- **`N = 1` (`sites = [s0]`)**: lift the return token to stack top, `POP`, and
  `Terminator.jump s0.target` (`1 + retc` bytes — `0` jump bytes after
  `BlockReorder.reorderProgram` places `s0.target` immediately next!).
- **`N = 2` (`sites = [s0, s1]`, `s0.token ≠ s1.token`)**: lift the return token
  to stack top, test with `ISZERO` (if either token is `0`, `1` byte!) or
  `PUSH s1.token; EQ`, and `Terminator.jumpi` directly to the two caller return
  labels (`BlockReorder.reorderProgram` places the fallthrough return label next!).

Each specialized return block remains **one single `TypedCfg` block**, preserving
`cfgFuel` 1-to-1 while strictly reducing `CompiledBlock.fuelBudget`.
-/

namespace EvmCompiler
namespace TypedCfg
namespace ReturnDispatchOpt

open Assembly (EVMState SameRuntimeData)
open InteractionSemantics
open InteractionCongruence
open Peephole

/-! ## 1. Certificate Format & Static Validator -/

/-- Maps each procedure block label `lbl` to `(retLbl, above)`, where `retLbl`
is the owning `.returnDispatch` block and `above` is the number of stack words
above that procedure's return token at entry to `lbl`. Top-level (`main`) blocks
are omitted (`certLookup cert lbl = none`). -/
abbrev Cert := List (Label × (Label × Nat))

def certLookup (cert : Cert) (lbl : Label) : Option (Label × Nat) :=
  (cert.find? (fun p => p.1 == lbl)).map Prod.snd

def retDispatchInfo? (program : Program) (retLbl : Label) :
    Option (Nat × List ReturnSite) := do
  let rb ← program.findBlock? retLbl
  match rb.term with
  | .returnDispatch retc sites =>
      if rb.output.returnTokenDepth? = some retc ∧
          (sites.map ReturnSite.token).Nodup then
        some (retc, sites)
      else
        none
  | _ => none

inductive AbsState where
  | normal (owner : Option (Label × Nat))
  | calling
      (callerOwner : Option (Label × Nat))
      (calleeRet : Label)
      (returnTarget : Label)
      (calleeRetc : Nat)
      (above : Nat)
      (pulled : Nat)
  deriving DecidableEq, Repr

def isAllowedTopInstr : Instr → Bool
  | .returnToken _ | .unwind _ => false
  | _ => true

def stepAbove? (above : Nat) : Instr → Option Nat
  | .push _ => some (above + 1)
  | .dup d => if d < 16 then some (above + 1) else none
  | .pop => if 1 ≤ above then some (above - 1) else none
  | .swap d => if d < 16 ∧ d + 2 ≤ above then some above else none
  | .prim op =>
      match op.stackArity? with
      | some (inA, outA) =>
          if inA ≤ above then some (above - inA + outA) else none
      | none => none
  | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ => some above
  | .returnToken _ | .unwind _ => none

def callerPullOk (callerOwner : Option (Label × Nat)) (pulled d : Nat) : Bool :=
  match callerOwner with
  | none => true
  | some (_, cAboveBefore) => decide (pulled + (d + 1) ≤ cAboveBefore)

def stepInstr? (program : Program) (calleeHint? : Option Label)
    (st : AbsState) (instr : Instr) : Option AbsState :=
  match st with
  | .normal owner =>
      match instr with
      | .returnToken tok => do
          let calleeRet ← calleeHint?
          let (calleeRetc, sites) ← retDispatchInfo? program calleeRet
          let returnTarget ← Block.ReturnSite.findTarget? tok sites
          some (.calling owner calleeRet returnTarget calleeRetc 0 0)
      | _ =>
          match owner with
          | none =>
              if isAllowedTopInstr instr then some (.normal none) else none
          | some (retLbl, above) => do
              let above' ← stepAbove? above instr
              some (.normal (some (retLbl, above')))
  | .calling callerOwner calleeRet returnTarget calleeRetc above pulled =>
      match above, instr with
      | 0, .swap d =>
          if d < 16 && callerPullOk callerOwner pulled d then
            some (.calling callerOwner calleeRet returnTarget calleeRetc
              (d + 1) (pulled + (d + 1)))
          else
            none
      | _, _ => do
          let above' ← stepAbove? above instr
          some (.calling callerOwner calleeRet returnTarget calleeRetc
            above' pulled)

def runAbsBody? (program : Program) (calleeHint? : Option Label) :
    List Instr → AbsState → Option AbsState
  | [], st => some st
  | i :: rest, st => do
      let st' ← stepInstr? program calleeHint? st i
      runAbsBody? program calleeHint? rest st'

def checkCallReturnCompat (cert : Cert)
    (callerOwner : Option (Label × Nat))
    (returnTarget : Label) (calleeRetc pulled : Nat) : Bool :=
  match certLookup cert returnTarget with
  | none => true
  | some (cRet, cAboveAfter) =>
      match callerOwner with
      | some (cRet0, cAboveBefore) =>
          decide (cRet0 = cRet ∧
            pulled ≤ cAboveBefore ∧
            calleeRetc ≤ cAboveAfter ∧
            cAboveBefore - pulled = cAboveAfter - calleeRetc)
      | none => false

def checkTerm (program : Program) (cert : Cert) (blkLabel : Label)
    (st : AbsState) (term : Terminator) : Bool :=
  match st with
  | .calling callerOwner calleeRet returnTarget calleeRetc above pulled =>
      match term with
      | .jump tgt | .fallthrough tgt =>
          decide (certLookup cert tgt = some (calleeRet, above)) &&
            checkCallReturnCompat cert callerOwner returnTarget calleeRetc pulled
      | _ => false
  | .normal owner =>
      match term with
      | .jump tgt | .fallthrough tgt =>
          decide (certLookup cert tgt = owner)
      | .jumpi t1 t2 =>
          match owner with
          | none =>
              decide (certLookup cert t1 = none ∧ certLookup cert t2 = none)
          | some (retLbl, above) =>
              decide (1 ≤ above ∧
                certLookup cert t1 = some (retLbl, above - 1) ∧
                certLookup cert t2 = some (retLbl, above - 1))
      | .returnDispatch retc sites =>
          decide (owner = some (blkLabel, retc) ∧
            retDispatchInfo? program blkLabel = some (retc, sites))
      | .halt _ | .invalid => true

def calleeHintOf (cert : Cert) (term : Terminator) : Option Label :=
  match term with
  | .jump tgt | .fallthrough tgt => (certLookup cert tgt).map Prod.fst
  | _ => none

def checkBlock (program : Program) (cert : Cert) (b : Block) : Bool :=
  let init := AbsState.normal (certLookup cert b.label)
  let hint := calleeHintOf cert b.term
  match runAbsBody? program hint b.body init with
  | some endSt => checkTerm program cert b.label endSt b.term
  | none => false

def checkCert (program : Program) (cert : Cert) : Bool :=
  decide (certLookup cert program.entry = none) &&
    program.blocks.all (checkBlock program cert)

/-! ## 2. Block Rewrite & Untrusted Certificate Solver -/

/-- `[.swap 0, .swap 1, ..., .swap (depth - 1)]` lifts index `depth` to index `0`
while preserving indices `0..depth-1` in their original order at `1..depth`. -/
def liftCfg : Nat → List Instr
  | 0 => []
  | d + 1 => liftCfg d ++ [.swap d]

def specializeBlock? (program : Program) (cert : Cert) (b : Block) : Option Block :=
  match b.term with
  | .returnDispatch retc sites =>
      if certLookup cert b.label = some (b.label, retc) ∧
          retDispatchInfo? program b.label = some (retc, sites) ∧
          retc ≤ 16 then
        let baseOut := b.output.erase retc
        match sites with
        | [s0] =>
            some
              { b with
                body := b.body ++ liftCfg retc ++ [.pop] ++
                  MetadataStrip.footerFor baseOut
                output := baseOut
                term := .jump s0.target }
        | [s0, s1] =>
            let condOut : Shape := { baseOut with slots := .word :: baseOut.slots }
            let zero := EvmYul.UInt256.ofNat 0
            if s1.token = zero then
              some
                { b with
                  body := b.body ++ liftCfg retc ++ [.push s0.token, .prim .eq] ++
                    MetadataStrip.footerFor condOut
                  output := condOut
                  term := .jumpi s0.target s1.target }
            else
              some
                { b with
                  body := b.body ++ liftCfg retc ++ [.push s1.token, .prim .eq] ++
                    MetadataStrip.footerFor condOut
                  output := condOut
                  term := .jumpi s1.target s0.target }
        | _ => none
      else
        none
  | _ => none

def editRetBlock (program : Program) (cert : Cert) (b : Block) : Block :=
  (specializeBlock? program cert b).getD b

def rewriteWithCert (program : Program) (cert : Cert) : Program :=
  { program with blocks := program.blocks.map (editRetBlock program cert) }

private def firstReturnToken? : List Instr → Option Word
  | [] => none
  | .returnToken tok :: _ => some tok
  | _ :: rest => firstReturnToken? rest

/-- Fast fixed-point propagation computing `Cert` from `returnTokenDepth?` and
intra-procedural / call-return edges. Untrusted: validated by `checkCert`. -/
def solveCert (program : Program) : Cert := Id.run do
  let mut hasToken : Std.HashMap Label Nat := {}
  let mut owner : Std.HashMap Label Label := {}
  let mut sitesMap : Std.HashMap Label (List ReturnSite) := {}
  for b in program.blocks do
    if let some d := b.input.returnTokenDepth? then
      hasToken := hasToken.insert b.label d
    if let .returnDispatch _ sites := b.term then
      owner := owner.insert b.label b.label
      sitesMap := sitesMap.insert b.label sites
  let mut changed := true
  let mut fuel := program.blocks.length + 1
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    for b in program.blocks do
      if hasToken.contains b.label then
        match firstReturnToken? b.body with
        | none =>
            match b.term with
            | .returnDispatch _ _ => pure ()
            | _ =>
                for t in b.term.targets do
                  if hasToken.contains t then
                    match owner[b.label]?, owner[t]? with
                    | some ob, none =>
                        owner := owner.insert t ob
                        changed := true
                    | none, some ot =>
                        owner := owner.insert b.label ot
                        changed := true
                    | _, _ => pure ()
        | some tok =>
            if owner[b.label]?.isNone then
              match b.term with
              | .jump tgt | .fallthrough tgt =>
                  if let some calleeRet := owner[tgt]? then
                    if let some sites := sitesMap[calleeRet]? then
                      if let some retTgt := Block.ReturnSite.findTarget? tok sites then
                        if let some callerRet := owner[retTgt]? then
                          owner := owner.insert b.label callerRet
                          changed := true
              | _ => pure ()
  let mut cert : Cert := []
  for b in program.blocks do
    if let some retLbl := owner[b.label]? then
      if let some d := hasToken[b.label]? then
        cert := (b.label, (retLbl, d)) :: cert
  return cert.reverse

def hasSmallReturnDispatch (program : Program) : Bool :=
  program.blocks.any fun b =>
    match b.term with
    | .returnDispatch retc sites => decide (1 ≤ sites.length ∧ sites.length ≤ 2 ∧ retc ≤ 16)
    | _ => false

def optimizeProgram (program : Program) : Program :=
  if hasSmallReturnDispatch program then
    let cert := solveCert program
    if checkCert program cert then
      let next := rewriteWithCert program cert
      if next.wellTyped? && next.programCounterIndependent? then
        BlockReorder.reorderProgram next
      else
        program
    else
      program
  else
    program

/-! ## 3. Structural Lemmas -/

@[simp] theorem editRetBlock_label (p : Program) (c : Cert) (b : Block) :
    (editRetBlock p c b).label = b.label := by
  unfold editRetBlock specializeBlock?
  cases b.term with
  | returnDispatch retc sites =>
      dsimp only
      by_cases hG : certLookup c b.label = some (b.label, retc) ∧
          retDispatchInfo? p b.label = some (retc, sites) ∧ retc ≤ 16
      · rw [if_pos hG]
        cases sites with
        | nil => rfl
        | cons s0 rest =>
            cases rest with
            | nil => rfl
            | cons s1 rest2 =>
                cases rest2 with
                | nil =>
                    dsimp only
                    split <;> rfl
                | cons _ _ => rfl
      · rw [if_neg hG]; rfl
  | _ => rfl

@[simp] theorem rewriteWithCert_entry (p : Program) (c : Cert) :
    (rewriteWithCert p c).entry = p.entry := rfl

theorem findBlock?_rewriteWithCert (p : Program) (c : Cert) (lbl : Label) :
    (rewriteWithCert p c).findBlock? lbl =
      (p.findBlock? lbl).map (editRetBlock p c) := by
  simp only [rewriteWithCert, Program.findBlock?]
  induction p.blocks with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.find?_cons, editRetBlock_label]
      by_cases h : (b.label == lbl) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, if_false]; exact ih

@[simp] theorem optimizeProgram_entry (p : Program) :
    (optimizeProgram p).entry = p.entry := by
  unfold optimizeProgram
  dsimp only
  split
  · split
    · split
      · exact BlockReorder.reorderProgram_entry _
      · rfl
    · rfl
  · rfl

theorem optimizeProgram_wellTyped {p : Program} (h : p.WellTyped) :
    (optimizeProgram p).WellTyped := by
  unfold optimizeProgram
  by_cases hH : hasSmallReturnDispatch p = true
  · rw [if_pos hH]; dsimp only
    by_cases hC : checkCert p (solveCert p) = true
    · rw [if_pos hC]
      by_cases hW : ((rewriteWithCert p (solveCert p)).wellTyped? &&
          (rewriteWithCert p (solveCert p)).programCounterIndependent?) = true
      · rw [if_pos hW]
        exact BlockReorder.wellTyped_reorderProgram _
          (Program.wellTyped_of_check ((Bool.and_eq_true _ _).mp hW).1)
      · rw [if_neg hW]; exact h
    · rw [if_neg hC]; exact h
  · rw [if_neg hH]; exact h

theorem optimizeProgram_programCounterIndependent {p : Program}
    (h : p.ProgramCounterIndependent) :
    (optimizeProgram p).ProgramCounterIndependent := by
  unfold optimizeProgram
  by_cases hH : hasSmallReturnDispatch p = true
  · rw [if_pos hH]; dsimp only
    by_cases hC : checkCert p (solveCert p) = true
    · rw [if_pos hC]
      by_cases hW : ((rewriteWithCert p (solveCert p)).wellTyped? &&
          (rewriteWithCert p (solveCert p)).programCounterIndependent?) = true
      · rw [if_pos hW]
        exact BlockReorder.programCounterIndependent_reorderProgram _
          (Program.programCounterIndependent_of_check ((Bool.and_eq_true _ _).mp hW).2)
      · rw [if_neg hW]; exact h
    · rw [if_neg hC]; exact h
  · rw [if_neg hH]; exact h

/-! ## 4. Dynamic Call-Frame Invariant & Instruction/Body Preservation -/

inductive FramesOnStack (program : Program) (cert : Cert) :
    Option (Label × Nat) → List Word → Prop where
  | topLevel (stack : List Word) :
      FramesOnStack program cert none stack
  | inProc {retLbl : Label} {above : Nat}
      {top : List Word} {tok : Word} {callerStack : List Word}
      {retc : Nat} {sites : List ReturnSite} {returnTarget : Label}
      (hTopLen : top.length = above)
      (hRetInfo : retDispatchInfo? program retLbl = some (retc, sites))
      (hFindSite : Block.ReturnSite.findTarget? tok sites = some returnTarget)
      (hCallerLe : ∀ callerRet callerAboveAfter,
        certLookup cert returnTarget = some (callerRet, callerAboveAfter) →
          retc ≤ callerAboveAfter)
      (hCallerFrames : ∀ callerRet callerAboveAfter,
        certLookup cert returnTarget = some (callerRet, callerAboveAfter) →
          FramesOnStack program cert
            (some (callerRet, callerAboveAfter - retc)) callerStack) :
      FramesOnStack program cert (some (retLbl, above)) (top ++ tok :: callerStack)

def CallerRealized (program : Program) (cert : Cert)
    (callerOwner : Option (Label × Nat)) (pulled : Nat)
    (callerRest : List Word) : Prop :=
  match callerOwner with
  | none => True
  | some (cRet, cAboveBefore) =>
      pulled ≤ cAboveBefore ∧
        FramesOnStack program cert
          (some (cRet, cAboveBefore - pulled)) callerRest

theorem framesOnStack_some_inv
    {program : Program} {cert : Cert} {retLbl : Label} {above : Nat}
    {stk : List Word}
    (h : FramesOnStack program cert (some (retLbl, above)) stk) :
    ∃ top tok callerStack retc sites returnTarget,
      stk = top ++ tok :: callerStack ∧
      top.length = above ∧
      retDispatchInfo? program retLbl = some (retc, sites) ∧
      Block.ReturnSite.findTarget? tok sites = some returnTarget ∧
      (∀ callerRet callerAboveAfter,
        certLookup cert returnTarget = some (callerRet, callerAboveAfter) →
          retc ≤ callerAboveAfter) ∧
      (∀ callerRet callerAboveAfter,
        certLookup cert returnTarget = some (callerRet, callerAboveAfter) →
          FramesOnStack program cert
            (some (callerRet, callerAboveAfter - retc)) callerStack) := by
  cases h with
  | inProc hTL hRI hFS hCLe hCF =>
      exact ⟨_, _, _, _, _, _, rfl, hTL, hRI, hFS, hCLe, hCF⟩

def AbsRealized (program : Program) (cert : Cert) :
    AbsState → List Word → Prop
  | .normal owner, stack =>
      FramesOnStack program cert owner stack
  | .calling callerOwner calleeRet returnTarget calleeRetc above pulled, stack =>
      ∃ top tok callerRest retc0 sites,
        top.length = above ∧
        stack = top ++ tok :: callerRest ∧
        retDispatchInfo? program calleeRet = some (retc0, sites) ∧
        retc0 = calleeRetc ∧
        Block.ReturnSite.findTarget? tok sites = some returnTarget ∧
        CallerRealized program cert callerOwner pulled callerRest

theorem allDone_of_rel_left {ε α β : Type}
    {R : Except ε α → Except ε β → Prop}
    {P : Except ε α → Prop}
    {m1 : Simulation.Interaction ε α} {m2 : Simulation.Interaction ε β}
    (hRel : Simulation.Interaction.Rel R m1 m2)
    (hAll : Simulation.Interaction.AllDone P m1) :
    Simulation.Interaction.AllDone (fun b => ∃ a, P a ∧ R a b) m2 := by
  induction hRel with
  | done hR =>
      cases hAll with
      | done hP => exact .done ⟨_, hP, hR⟩
  | request hK ih =>
      cases hAll with
      | request hPK => exact .request (fun resp => ih resp (hPK resp))

theorem primOp_openStep_preserves_suffix
    {op : Assembly.PrimOp} {inA outA : Nat}
    (st : EVMState) (top hidden : List Word)
    (hStack : st.stack = top ++ hidden)
    (hArity : op.stackArity? = some (inA, outA))
    (hInLe : inA ≤ top.length) :
    Simulation.Interaction.AllDone
      (fun res =>
        match res with
        | .error _ => True
        | .ok final =>
            ∃ top', top'.length = top.length - inA + outA ∧
              final.stack = top' ++ hidden)
      (Assembly.InteractionSemantics.PrimOp.openStep op st) := by
  let base : EVMState := { st with stack := top }
  have hStEq : ({ base with stack := base.stack ++ hidden } : EVMState) = st := by
    cases st; simpa [base] using hStack.symm
  have hRel :=
    Assembly.InteractionPreservation.PrimOp.openStep_append_stack_rel_of_stackArity_le
      base hidden hArity (by simpa [base] using hInLe)
  rw [hStEq] at hRel
  have hAr :=
    Assembly.InteractionPreservation.PrimOp.openStep_realizesStackArity
      (state := base) hArity
  have hComb := allDone_of_rel_left hRel hAr
  refine Simulation.Interaction.AllDone.mono hComb ?_
  intro res ⟨a, hPa, hRab⟩
  cases res with
  | error _ => exact True.intro
  | ok final =>
      cases hRab with
      | ok hSuf =>
          rename_i baseFinal
          change baseFinal.stack.length = top.length - inA + outA at hPa
          have hStkEq : final.stack = baseFinal.stack ++ hidden :=
            SameRuntimeData.stack_eq hSuf
          exact ⟨baseFinal.stack, hPa, hStkEq⟩

theorem evmDup_ok_stack {n : Nat} {st final : EVMState}
    (h : EvmYul.dup n st = .ok final) :
    ∃ w, final.stack = w :: st.stack := by
  unfold EvmYul.dup at h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq] at h
    subst final
    exact ⟨_, rfl⟩
  · simp at h

theorem allDone_any_outcome {ε α : Type} {P : Except ε α → Prop}
    (hP : ∀ r, P r) :
    ∀ (m : Simulation.Interaction ε α), Simulation.Interaction.AllDone P m
  | .done r => .done (hP r)
  | .request _ k => .request (fun resp => allDone_any_outcome hP (k resp))

theorem evmSwap_ok_length {n : Nat} {st final : EVMState}
    (h : EvmYul.swap n st = .ok final) :
    n + 1 ≤ st.stack.length := by
  unfold EvmYul.swap at h
  dsimp only at h
  by_cases hEq : (List.take (n + 1) st.stack).length = n + 1
  · rw [List.length_take] at hEq
    omega
  · rw [if_neg hEq] at h
    cases h

theorem stepAbove?_preserves_prefix
    {above above' : Nat} {instr : Instr} {shape : Shape} {st : EVMState}
    {top hidden : List Word}
    (hStep : stepAbove? above instr = some above')
    (hStack : st.stack = top ++ hidden)
    (hTopLen : top.length = above) :
    Simulation.Interaction.AllDone
      (fun res =>
        match res with
        | .error _ => True
        | .ok final =>
            ∃ top', top'.length = above' ∧ final.stack = top' ++ hidden)
      (InteractionSemantics.Instr.openRunState instr shape st) := by
  cases instr with
  | push v =>
      simp only [stepAbove?, Option.some.injEq] at hStep
      subst above'
      refine .done ?_
      show ∃ top', top'.length = above + 1 ∧ (v :: st.stack) = top' ++ hidden
      exact ⟨v :: top, by simp [hTopLen], by simp [hStack]⟩
  | dup d =>
      simp only [stepAbove?] at hStep
      by_cases hd16 : d < 16
      · rw [if_pos hd16] at hStep
        simp only [Option.some.injEq] at hStep
        subst above'
        rw [InteractionSemantics.Instr.openRunState_eq_done_of_not_prim (by intro op h; cases h)]
        rw [VirtualStack.runState_dup_eq_evmDup hd16 shape st]
        cases hRun : EvmYul.dup (d + 1) st with
        | error _ => exact .done True.intro
        | ok final =>
            obtain ⟨w, hw⟩ := evmDup_ok_stack hRun
            exact .done ⟨w :: top, by simp [hTopLen], by simp [hw, hStack]⟩
      · rw [if_neg hd16] at hStep; cases hStep
  | pop =>
      simp only [stepAbove?] at hStep
      by_cases h1 : 1 ≤ above
      · rw [if_pos h1] at hStep
        simp only [Option.some.injEq] at hStep
        subst above'
        rw [InteractionSemantics.Instr.openRunState_eq_done_of_not_prim (by intro op h; cases h)]
        cases top with
        | nil => simp only [List.length_nil] at hTopLen; omega
        | cons hd tl =>
            rcases st with ⟨sh, pc, stk, ex⟩
            change stk = hd :: (tl ++ hidden) at hStack
            subst stk
            have hPop : Assembly.PrimOp.pop.step ⟨sh, pc, hd :: (tl ++ hidden), ex⟩ =
                .ok ((⟨sh, pc, hd :: (tl ++ hidden), ex⟩ : EVMState).replaceStackAndIncrPC (tl ++ hidden) 1) := rfl
            simp only [Instr.runState, hPop]
            have hTlLen : tl.length = above - 1 := by
              simp only [List.length_cons] at hTopLen; omega
            exact .done ⟨tl, hTlLen, rfl⟩
      · rw [if_neg h1] at hStep; cases hStep
  | swap d =>
      simp only [stepAbove?] at hStep
      by_cases hG : d < 16 ∧ d + 2 ≤ above
      · rw [if_pos hG] at hStep
        rcases hG with ⟨hd16, hdLe⟩
        simp only [Option.some.injEq] at hStep
        subst above'
        rw [InteractionSemantics.Instr.openRunState_eq_done_of_not_prim (by intro op h; cases h)]
        rw [VirtualStack.runState_swap_eq_evmSwap hd16 shape st]
        have hStackLen : (d + 1) + 1 ≤ st.stack.length := by
          rw [hStack, List.length_append, hTopLen]; omega
        rw [Peephole.swap_eq_of_depth (by omega) hStackLen]
        refine .done ⟨ShuffleCanon.applySwap (d + 1) top, ?_, ?_⟩
        · rw [ShuffleCanon.length_applySwap, hTopLen]
        · show ShuffleCanon.applySwap (d + 1) st.stack =
            ShuffleCanon.applySwap (d + 1) top ++ hidden
          rw [hStack, ShuffleCanon.applySwap_append_left (d + 1) top hidden (by omega)]
      · rw [if_neg hG] at hStep; cases hStep
  | prim op =>
      simp only [stepAbove?] at hStep
      cases hAr : op.stackArity? with
      | none => simp [hAr] at hStep
      | some ar =>
          rcases ar with ⟨inA, outA⟩
          simp only [hAr] at hStep
          by_cases hInLe : inA ≤ above
          · rw [if_pos hInLe] at hStep
            simp only [Option.some.injEq] at hStep
            subst above'
            have hP := primOp_openStep_preserves_suffix st top hidden hStack hAr
              (by rw [hTopLen]; exact hInLe)
            refine Simulation.Interaction.AllDone.mono hP ?_
            intro res hR
            cases res with
            | error _ => exact True.intro
            | ok final =>
                obtain ⟨top', hL, hS⟩ := hR
                rw [hTopLen] at hL
                exact ⟨top', hL, hS⟩
          · rw [if_neg hInLe] at hStep; cases hStep
  | bindLocals _ _ | bindScratch _ _ _ | relabel _ =>
      simp only [stepAbove?, Option.some.injEq] at hStep
      subst above'
      exact .done ⟨top, hTopLen, hStack⟩
  | returnToken _ | unwind _ =>
      simp [stepAbove?] at hStep

theorem stepInstr?_normal_non_token
    {program : Program} {calleeHint? : Option Label}
    {owner : Option (Label × Nat)} {instr : Instr}
    (hNotTok : ∀ tok, instr ≠ .returnToken tok) :
    stepInstr? program calleeHint? (.normal owner) instr =
      (match owner with
        | none => if isAllowedTopInstr instr then some (.normal none) else none
        | some (retLbl, above) =>
            (stepAbove? above instr).bind (fun above' =>
              some (.normal (some (retLbl, above'))))) := by
  cases instr with
  | returnToken tok => exact False.elim (hNotTok tok rfl)
  | _ => rfl

theorem stepInstr?_preserves_absRealized
    {program : Program} {cert : Cert} {calleeHint? : Option Label}
    {abs1 abs2 : AbsState} {instr : Instr} {shape : Shape} {st : EVMState}
    (hStep : stepInstr? program calleeHint? abs1 instr = some abs2)
    (hReal : AbsRealized program cert abs1 st.stack) :
    Simulation.Interaction.AllDone
      (fun res =>
        match res with
        | .error _ => True
        | .ok final => AbsRealized program cert abs2 final.stack)
      (InteractionSemantics.Instr.openRunState instr shape st) := by
  cases abs1 with
  | normal owner =>
      by_cases hIsTok : ∃ tok, instr = .returnToken tok
      · rcases hIsTok with ⟨tok, rfl⟩
        unfold stepInstr? at hStep
        cases hHint : calleeHint? with
        | none => simp [hHint] at hStep
        | some calleeRet =>
            simp only [hHint, Bind.bind, Option.bind] at hStep
            cases hRI : retDispatchInfo? program calleeRet with
            | none => simp [hRI] at hStep
            | some pair =>
                rcases pair with ⟨calleeRetc, sites⟩
                simp only [hRI] at hStep
                cases hFT : Block.ReturnSite.findTarget? tok sites with
                | none => simp [hFT] at hStep
                | some returnTarget =>
                    simp only [hFT, Option.some.injEq] at hStep
                    subst abs2
                    refine .done ?_
                    show AbsRealized program cert
                      (.calling owner calleeRet returnTarget calleeRetc 0 0)
                      (tok :: st.stack)
                    refine ⟨[], tok, st.stack, calleeRetc, sites,
                      rfl, rfl, hRI, rfl, hFT, ?_⟩
                    cases owner with
                    | none => exact True.intro
                    | some p =>
                        rcases p with ⟨cRet, cAbove⟩
                        exact ⟨Nat.zero_le _, by simpa using hReal⟩
      · have hNotTok : ∀ tok, instr ≠ .returnToken tok :=
          fun tok h => hIsTok ⟨tok, h⟩
        rw [stepInstr?_normal_non_token hNotTok] at hStep
        cases owner with
        | none =>
            dsimp only at hStep
            split at hStep
            · simp only [Option.some.injEq] at hStep
              subst abs2
              refine allDone_any_outcome ?_ (InteractionSemantics.Instr.openRunState instr shape st)
              intro res
              cases res with
              | error _ => exact True.intro
              | ok final => exact FramesOnStack.topLevel final.stack
            · cases hStep
        | some p =>
            rcases p with ⟨retLbl, above⟩
            dsimp only [Bind.bind, Option.bind] at hStep
            cases hSA : stepAbove? above instr with
            | none => rw [hSA] at hStep; cases hStep
            | some above' =>
                rw [hSA] at hStep
                simp only [Option.some.injEq] at hStep
                subst abs2
                obtain ⟨top, tok, callerStack, retc, sites, returnTarget,
                  hStEq, hTL, hRI, hFS, hCLe, hCF⟩ := framesOnStack_some_inv hReal
                have hPref := stepAbove?_preserves_prefix (shape := shape) (st := st)
                  hSA hStEq hTL
                refine Simulation.Interaction.AllDone.mono hPref ?_
                intro res hR
                cases res with
                | error _ => exact True.intro
                | ok final =>
                    dsimp only
                    obtain ⟨top', hTL', hStk'⟩ := hR
                    show FramesOnStack program cert (some (retLbl, above')) final.stack
                    rw [hStk']
                    exact FramesOnStack.inProc hTL' hRI hFS hCLe hCF
  | calling callerOwner calleeRet returnTarget calleeRetc above pulled =>
      rcases hReal with ⟨top, tok, callerRest, retc0, sites,
        hTopLen, hStack, hRI, rfl, hFT, hCaller⟩
      by_cases hZeroSwap : above = 0 ∧ ∃ d, instr = .swap d
      · rcases hZeroSwap with ⟨rfl, d, rfl⟩
        unfold stepInstr? at hStep
        dsimp only at hStep
        by_cases hG : (decide (d < 16) && callerPullOk callerOwner pulled d) = true
        · rw [if_pos hG] at hStep
          have hGParts := (Bool.and_eq_true _ _).mp hG
          have hd16 : d < 16 := of_decide_eq_true hGParts.1
          have hCallerOk := hGParts.2
          simp only [Option.some.injEq] at hStep
          subst abs2
          have hTopNil : top = [] := List.eq_nil_of_length_eq_zero hTopLen
          subst top
          simp only [List.nil_append] at hStack
          rw [InteractionSemantics.Instr.openRunState_eq_done_of_not_prim (by intro op h; cases h)]
          rw [VirtualStack.runState_swap_eq_evmSwap hd16 shape st]
          cases hRun : EvmYul.swap (d + 1) st with
          | error _ => exact .done True.intro
          | ok final =>
              have hLen := evmSwap_ok_length hRun
              rw [Peephole.swap_eq_of_depth (by omega) hLen] at hRun
              simp only [Except.ok.injEq] at hRun
              subst final
              have hCRLen : d + 1 ≤ callerRest.length := by
                rw [hStack] at hLen; simp only [List.length_cons] at hLen; omega
              let mid := callerRest.take d
              have hMidLen : mid.length = d := by
                simp [mid]; omega
              have hIdx : d < callerRest.length := by omega
              let last := callerRest[d]'hIdx
              let rest' := callerRest.drop (d + 1)
              have hCRDecomp : callerRest = mid ++ [last] ++ rest' := by
                have h1 : callerRest.take (d + 1) = mid ++ [last] := by
                  show callerRest.take (d + 1) = callerRest.take d ++ [callerRest[d]'hIdx]
                  rw [List.take_add_one, List.getElem?_eq_getElem hIdx]
                  rfl
                calc
                  callerRest = callerRest.take (d + 1) ++ callerRest.drop (d + 1) :=
                    (List.take_append_drop (d + 1) callerRest).symm
                  _ = mid ++ [last] ++ rest' := by rw [h1]
              have hAp : ShuffleCanon.applySwap (d + 1) st.stack =
                  (last :: mid) ++ tok :: rest' := by
                have hStk2 : st.stack = tok :: mid ++ [last] ++ rest' := by
                  rw [hStack, hCRDecomp]; simp [List.append_assoc]
                rw [hStk2, ← hMidLen,
                  Peephole.applySwap_swap_decomp tok last mid rest']
                simp
              refine .done ⟨last :: mid, tok, rest', retc0, sites,
                by simp [hMidLen], hAp, hRI, rfl, hFT, ?_⟩
              cases callerOwner with
              | none => exact True.intro
              | some cp =>
                  rcases cp with ⟨cRet, cAboveBefore⟩
                  simp only [callerPullOk] at hCallerOk
                  have hCOk : pulled + (d + 1) ≤ cAboveBefore := of_decide_eq_true hCallerOk
                  rcases hCaller with ⟨hPulledLe, hFCal⟩
                  refine ⟨hCOk, ?_⟩
                  obtain ⟨cTop, cTok, grandCaller, cRetc, cSites, cRetTgt,
                    hCREq, hCTL, hCRI, hCFS, hCCLe, hCCF⟩ := framesOnStack_some_inv hFCal
                  show FramesOnStack program cert
                    (some (cRet, cAboveBefore - (pulled + (d + 1))))
                    (callerRest.drop (d + 1))
                  rw [hCREq, List.drop_append_of_le_length (by omega)]
                  exact FramesOnStack.inProc
                    (by simp only [List.length_drop, hCTL]; omega)
                    hCRI hCFS hCCLe hCCF
        · rw [if_neg hG] at hStep; cases hStep
      · have hStepEq :
            stepInstr? program calleeHint?
              (.calling callerOwner calleeRet returnTarget retc0 above pulled) instr =
              (stepAbove? above instr).bind (fun above' =>
                some (.calling callerOwner calleeRet returnTarget retc0 above' pulled)) := by
          cases above with
          | zero =>
              cases instr with
              | swap d => exact False.elim (hZeroSwap ⟨rfl, d, rfl⟩)
              | _ => rfl
          | succ n =>
              cases instr <;> rfl
        rw [hStepEq] at hStep
        cases hSA : stepAbove? above instr with
        | none => rw [hSA] at hStep; cases hStep
        | some above' =>
            simp only [hSA, Option.bind_some, Option.some.injEq] at hStep
            subst abs2
            have hPref := stepAbove?_preserves_prefix (shape := shape) (st := st)
              hSA hStack hTopLen
            refine Simulation.Interaction.AllDone.mono hPref ?_
            intro res hR
            cases res with
            | error _ => exact True.intro
            | ok final =>
                obtain ⟨top', hTL', hStk'⟩ := hR
                exact ⟨top', tok, callerRest, retc0, sites,
                  hTL', hStk', hRI, rfl, hFT, hCaller⟩

theorem openRunAt_preserves_absRealized
    {program : Program} {cert : Cert} {calleeHint? : Option Label}
    {abs1 abs2 : AbsState} {instr : Instr} {input output : Shape} {st : EVMState}
    (hType : instr.type? input = some output)
    (hStep : stepInstr? program calleeHint? abs1 instr = some abs2)
    (hReal : AbsRealized program cert abs1 st.stack) :
    Simulation.Interaction.AllDone
      (fun res : Except EVMException (EVMState × Shape) =>
        match res with
        | .error _ => True
        | .ok pair => pair.2 = output ∧ AbsRealized program cert abs2 pair.1.stack)
      (InteractionSemantics.Instr.openRunAt instr input st) := by
  have hState := stepInstr?_preserves_absRealized (shape := input) hStep hReal
  have hMapped :
      Simulation.Interaction.AllDone
        (fun res : Except EVMException (EVMState × Shape) =>
          match res with
          | .error _ => True
          | .ok pair => pair.2 = output ∧ AbsRealized program cert abs2 pair.1.stack)
        (Simulation.Interaction.map (fun final => (final, output))
          (InteractionSemantics.Instr.openRunState instr input st)) := by
    refine Simulation.Interaction.AllDone.map (fun final => (final, output)) hState ?_ ?_
    · intro _ _; exact True.intro
    · intro final hF; exact ⟨rfl, hF⟩
  simpa [InteractionSemantics.Instr.openRunAt, TypedCfg.Control.Instr.runAt, hType,
    Simulation.Interaction.map] using hMapped

theorem openRunBody_preserves_absRealized :
    ∀ (body : List Instr) {program : Program} {cert : Cert}
      {calleeHint? : Option Label} {abs1 abs2 : AbsState}
      {input output : Shape} {st : EVMState},
      Block.bodyType? body input = some output →
      runAbsBody? program calleeHint? body abs1 = some abs2 →
      AbsRealized program cert abs1 st.stack →
      Simulation.Interaction.AllDone
        (fun res : Except EVMException (EVMState × Shape) =>
          match res with
          | .error _ => True
          | .ok pair => pair.2 = output ∧ AbsRealized program cert abs2 pair.1.stack)
        (InteractionSemantics.Block.openRunBody body input st)
  | [], _, _, _, abs1, abs2, input, output, st, hType, hAbs, hReal => by
      simp only [Block.bodyType?, Option.some.injEq] at hType
      simp only [runAbsBody?, Option.some.injEq] at hAbs
      subst hType; subst hAbs
      exact .done ⟨rfl, hReal⟩
  | instr :: rest, program, cert, calleeHint?, abs1, abs2, input, output, st,
      hType, hAbs, hReal => by
      cases hHeadT : instr.type? input with
      | none => simp [Block.bodyType?, hHeadT] at hType
      | some midShape =>
          have hRestT : Block.bodyType? rest midShape = some output := by
            simpa [Block.bodyType?, hHeadT] using hType
          unfold runAbsBody? at hAbs
          cases hHeadA : stepInstr? program calleeHint? abs1 instr with
          | none => simp [hHeadA] at hAbs
          | some midAbs =>
              simp only [hHeadA, Bind.bind, Option.bind] at hAbs
              rw [openRunBody_cons_eq]
              refine Simulation.Interaction.AllDone.bind
                (openRunAt_preserves_absRealized hHeadT hHeadA hReal) ?_ ?_
              · intro _ _; exact True.intro
              · intro pair ⟨hShapeEq, hMidReal⟩
                rw [hShapeEq]
                exact openRunBody_preserves_absRealized rest hRestT hAbs hMidReal

/-! ## 5. `liftCfg` Runtime Lemma & Terminator Transitions -/

theorem openRunBody_liftCfg :
    ∀ (front : List Word) (tok : Word) (suffix : List Word)
      (sIn sOut : Shape) (st : EVMState),
      front.length ≤ 16 →
      Block.bodyType? (liftCfg front.length) sIn = some sOut →
      st.stack = front ++ tok :: suffix →
      ∃ stOut,
        InteractionSemantics.Block.openRunBody (liftCfg front.length) sIn st =
          .done (.ok (stOut, sOut)) ∧
        stOut.toSharedState = st.toSharedState ∧
        stOut.stack = tok :: (front ++ suffix) := by
  intro front
  induction front using List.reverseRecOn with
  | nil =>
      intro tok suffix sIn sOut st _ hType hStack
      simp only [List.length_nil, liftCfg, Block.bodyType?, Option.some.injEq] at hType
      subst hType
      exact ⟨st, rfl, rfl, by simpa using hStack⟩
  | append_singleton pref last ih =>
      intro tok suffix sIn sOut st hLen16 hType hStack
      simp only [List.length_append, List.length_singleton] at hLen16 hType ⊢
      rw [liftCfg, MetadataStrip.bodyType?_append] at hType
      cases hMidT : Block.bodyType? (liftCfg pref.length) sIn with
      | none => simp [hMidT] at hType
      | some sMid =>
          rw [hMidT, Option.bind_some] at hType
          cases hSwapT : Instr.type? (.swap pref.length) sMid with
          | none => simp [Block.bodyType?, hSwapT] at hType
          | some sOut0 =>
              have hsOutEq : sOut0 = sOut := by
                simpa [Block.bodyType?, hSwapT] using hType
              subst hsOutEq
              have hStPref : st.stack = pref ++ last :: (tok :: suffix) := by
                simpa [List.append_assoc] using hStack
              obtain ⟨stMid, hRunPref, hMidSh, hMidStk⟩ :=
                ih last (tok :: suffix) sIn sMid st (by omega) hMidT hStPref
              rw [liftCfg, openRunBody_append, hRunPref]
              simp only [Simulation.Interaction.bind]
              have hd16 : pref.length < 16 := by omega
              have hMidLen : (pref.length + 1) + 1 ≤ stMid.stack.length := by
                rw [hMidStk]
                simp only [List.length_cons, List.length_append]
                omega
              have hSwapRun :
                  Instr.runState (.swap pref.length) sMid stMid =
                    .ok (stMid.replaceStackAndIncrPC
                      (ShuffleCanon.applySwap (pref.length + 1) stMid.stack) 1) := by
                rw [VirtualStack.runState_swap_eq_evmSwap hd16 sMid stMid]
                exact Peephole.swap_eq_of_depth (by omega) hMidLen
              rw [openRunBody_nonprim_cons (by intro op h; cases h)]
              simp only [TypedCfg.Instr.runAt, hSwapT, Option.elim_some, hSwapRun]
              let stFinal := stMid.replaceStackAndIncrPC
                (ShuffleCanon.applySwap (pref.length + 1) stMid.stack) 1
              refine ⟨stFinal, rfl, ?_, ?_⟩
              · simp [stFinal, EvmYul.EVM.State.replaceStackAndIncrPC,
                  EvmYul.EVM.State.incrPC, hMidSh]
              · show ShuffleCanon.applySwap (pref.length + 1) stMid.stack =
                  tok :: (pref ++ [last] ++ suffix)
                have hDecomp : stMid.stack = last :: pref ++ [tok] ++ suffix := by
                  simpa [List.append_assoc] using hMidStk
                rw [hDecomp, Peephole.applySwap_swap_decomp last tok pref suffix]
                simp [List.append_assoc]

theorem framesOnStack_after_call
    {program : Program} {cert : Cert}
    {callerOwner : Option (Label × Nat)}
    {calleeRet returnTarget : Label} {calleeRetc above pulled : Nat}
    {stack : List Word}
    (hCompat : checkCallReturnCompat cert callerOwner returnTarget calleeRetc pulled = true)
    (hAbs : AbsRealized program cert
      (.calling callerOwner calleeRet returnTarget calleeRetc above pulled) stack) :
    FramesOnStack program cert (some (calleeRet, above)) stack := by
  rcases hAbs with ⟨top, tok, callerRest, retc0, sites,
    hTopLen, hStack, hRI, rfl, hFT, hCaller⟩
  rw [hStack]
  unfold checkCallReturnCompat at hCompat
  refine .inProc hTopLen hRI hFT ?_ ?_
  · intro cRet cAboveAfter hL
    rw [hL] at hCompat
    cases callerOwner with
    | none => simp at hCompat
    | some cp =>
        rcases cp with ⟨cRet0, cAboveBefore⟩
        simp only [decide_eq_true_eq] at hCompat
        exact hCompat.2.2.1
  · intro cRet cAboveAfter hL
    rw [hL] at hCompat
    cases callerOwner with
    | none => simp at hCompat
    | some cp =>
        rcases cp with ⟨cRet0, cAboveBefore⟩
        simp only [decide_eq_true_eq] at hCompat
        rcases hCompat with ⟨rfl, _, _, hSubEq⟩
        rw [← hSubEq]
        exact hCaller.2

theorem framesOnStack_after_return
    {program : Program} {cert : Cert}
    {returnTarget : Label} {retc : Nat}
    {top callerStack : List Word}
    (hTopLen : top.length = retc)
    (hCallerLe : ∀ callerRet callerAboveAfter,
      certLookup cert returnTarget = some (callerRet, callerAboveAfter) →
        retc ≤ callerAboveAfter)
    (hCallerFrames : ∀ callerRet callerAboveAfter,
      certLookup cert returnTarget = some (callerRet, callerAboveAfter) →
        FramesOnStack program cert
          (some (callerRet, callerAboveAfter - retc)) callerStack) :
    FramesOnStack program cert (certLookup cert returnTarget) (top ++ callerStack) := by
  cases hL : certLookup cert returnTarget with
  | none => exact .topLevel _
  | some p =>
      rcases p with ⟨callerRet, callerAboveAfter⟩
      have hLe := hCallerLe callerRet callerAboveAfter hL
      have hF := hCallerFrames callerRet callerAboveAfter hL
      cases hF with
      | inProc hCTL hCRI hCFS hCCLe hCCF =>
          rename_i cTop cTok grand cRetc cSites cRetTgt
          rw [← List.append_assoc]
          exact .inProc
            (by simp only [List.length_append, hTopLen, hCTL]; omega)
            hCRI hCFS hCCLe hCCF

/-! ## 6. Whole-Program Step Relation & Open-Step Congruence -/

abbrev RetStepRel (program : Program) (cert : Cert)
    (label : Label) (st1 st2 : EVMState) : Prop :=
  SameRuntimeData st1 st2 ∧
    FramesOnStack program cert (certLookup cert label) st1.stack

theorem retStepRel_entry {program : Program} {cert : Cert}
    (hCert : checkCert program cert = true) (st : EVMState) :
    RetStepRel program cert program.entry st st := by
  unfold checkCert at hCert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCert
  refine ⟨SameRuntimeData.refl st, ?_⟩
  rw [hCert.1]
  exact .topLevel st.stack

abbrev RetOutcomeRel (program : Program) (cert : Cert) :
    Except EVMException Outcome → Except EVMException Outcome → Prop :=
  fun o1 o2 =>
    (∃ next s1 s2,
      o1 = .ok (.jump next s1) ∧
      o2 = .ok (.jump next s2) ∧
      RetStepRel program cert next s1 s2) ∨
    (InteractionCongruence.Block.RuntimeOutcomeRel o1 o2 ∧
      ∀ next s, o1 ≠ .ok (.jump next s))

theorem rel_and_allDone_left {ε α β : Type}
    {R : Except ε α → Except ε β → Prop}
    {P : Except ε α → Prop}
    {m1 : Simulation.Interaction ε α} {m2 : Simulation.Interaction ε β}
    (hRel : Simulation.Interaction.Rel R m1 m2)
    (hAll : Simulation.Interaction.AllDone P m1) :
    Simulation.Interaction.Rel (fun a b => P a ∧ R a b) m1 m2 := by
  induction hRel with
  | done hR =>
      cases hAll with
      | done hP => exact .done ⟨hP, hR⟩
  | request hK ih =>
      cases hAll with
      | request hPK => exact .request (fun resp => ih resp (hPK resp))

theorem footerFor_type_inv {s out : Shape}
    (h : Block.bodyType? (MetadataStrip.footerFor out) s = some out) :
    s.length = out.length ∧ s.tail = out.tail := by
  unfold MetadataStrip.footerFor Block.bodyType? at h
  dsimp only [Bind.bind, Option.bind] at h
  cases hB1 : Instr.type?
      (.bindLocals 0 (List.replicate out.length Shape.anonymousBinder)) s with
  | none => rw [hB1] at h; cases h
  | some sM =>
      have hL1 := Instr.length_of_type?_bindLocals hB1
      have hT1 := Instr.tail_of_type? hB1
      rw [hB1] at h
      dsimp only at h
      unfold Block.bodyType? at h
      dsimp only [Bind.bind, Option.bind] at h
      cases hB2 : Instr.type? (.relabel out) sM with
      | none => rw [hB2] at h; cases h
      | some sF =>
          have hL2 := Instr.length_of_type?_relabel hB2
          have hT2 := Instr.tail_of_type? hB2
          rw [hB2] at h
          dsimp only at h
          unfold Block.bodyType? at h
          simp only [Option.some.injEq] at h
          subst sF
          exact ⟨hL1.symm.trans hL2.symm, hT1.symm.trans hT2.symm⟩

private theorem isZero_zero_ne_zero :
    EvmYul.UInt256.isZero (EvmYul.UInt256.ofNat 0) ≠ EvmYul.UInt256.ofNat 0 := by
  decide

private theorem eq_self_ne_zero (w : Word) :
    EvmYul.UInt256.eq w w ≠ EvmYul.UInt256.ofNat 0 := by
  simp [EvmYul.UInt256.eq, EvmYul.UInt256.fromBool]
  decide

private theorem sameRuntimeData_of_shared_and_stack {s1 s2 : EVMState}
    (hSh : s1.toSharedState = s2.toSharedState) (hStk : s1.stack = s2.stack) :
    SameRuntimeData s1 s2 := by
  rcases s1 with ⟨sh1, pc1, stk1, ex1⟩
  rcases s2 with ⟨sh2, pc2, stk2, ex2⟩
  change sh1 = sh2 at hSh
  change stk1 = stk2 at hStk
  subst sh2; subst stk2
  rfl

private theorem retRel_jump {program : Program} {cert : Cert}
    (next : Label) (s1 s2 : EVMState)
    (hSame : SameRuntimeData s1 s2)
    (hFrames : FramesOnStack program cert (certLookup cert next) s1.stack) :
    Simulation.Interaction.Rel (RetOutcomeRel program cert)
      (pure (.jump next s1)) (pure (.jump next s2)) :=
  .done (Or.inl ⟨next, s1, s2, rfl, rfl, hSame, hFrames⟩)

private theorem match_except_pure_throw_eq_done (r : Except EVMException Outcome) :
    (match r with | .ok o => pure o | .error e => throw e :
      Simulation.Interaction EVMException Outcome) = .done r := by
  cases r <;> rfl

theorem unedited_term_congr
    {program : Program} {cert : Cert} {b : Block} {endSt : AbsState}
    {la ra : EVMState}
    (hTermOk : checkTerm program cert b.label endSt b.term = true)
    (hEndReal : AbsRealized program cert endSt la.stack)
    (hSame : SameRuntimeData la ra) :
    Simulation.Interaction.Rel (RetOutcomeRel program cert)
      (match TypedCfg.Block.runTermChecked b.output b.term la with
        | .ok o => pure o | .error e => throw e)
      (match TypedCfg.Block.runTermChecked b.output b.term ra with
        | .ok o => pure o | .error e => throw e) := by
  rw [match_except_pure_throw_eq_done, match_except_pure_throw_eq_done]
  have hTR := InteractionCongruence.Block.runTermChecked_runtimeRel
    (shape := b.output) (term := b.term) hSame
  refine .done ?_
  cases hL : TypedCfg.Block.runTermChecked b.output b.term la with
  | error e1 =>
      rw [hL] at hTR
      exact Or.inr ⟨hTR, by simp⟩
  | ok o1 =>
      rw [hL] at hTR
      cases o1 with
      | fallthrough _ | returnDispatch _ | halt _ _ | invalid _ =>
          exact Or.inr ⟨hTR, by simp⟩
      | jump next s1 =>
          have hRunL := TypedCfg.Block.runTerm_eq_of_runTermChecked_eq_ok hL
          cases hR : TypedCfg.Block.runTermChecked b.output b.term ra with
          | error _ => rw [hR] at hTR; cases hTR
          | ok o2 =>
              rw [hR] at hTR
              cases hTR with
              | ok hOut =>
                  cases hOut with
                  | jump _ hS12 =>
                      rename_i s2
                      refine Or.inl ⟨next, s1, s2, rfl, rfl, hS12, ?_⟩
                      -- Establish `FramesOnStack program cert (certLookup cert next) s1.stack`
                      cases endSt with
                      | calling callerOwner calleeRet returnTarget calleeRetc above pulled =>
                          cases hbT : b.term with
                          | jump tgt | fallthrough tgt =>
                              rw [hbT] at hRunL hTermOk
                              simp only [TypedCfg.Block.runTerm, Outcome.jump.injEq] at hRunL
                              rcases hRunL with ⟨rfl, rfl⟩
                              unfold checkTerm at hTermOk
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hTermOk
                              rw [hTermOk.1]
                              exact framesOnStack_after_call hTermOk.2 hEndReal
                          | jumpi _ _ | returnDispatch _ _ | halt _ | invalid =>
                              rw [hbT] at hTermOk; simp [checkTerm] at hTermOk
                      | normal owner =>
                          cases hbT : b.term with
                          | jump tgt | fallthrough tgt =>
                              rw [hbT] at hRunL hTermOk
                              simp only [TypedCfg.Block.runTerm, Outcome.jump.injEq] at hRunL
                              rcases hRunL with ⟨rfl, rfl⟩
                              unfold checkTerm at hTermOk
                              simp only [decide_eq_true_eq] at hTermOk
                              rw [hTermOk]
                              exact hEndReal
                          | jumpi t1 t2 =>
                              rw [hbT] at hRunL hTermOk
                              unfold TypedCfg.Block.runTerm at hRunL
                              cases hPop : la.stack.pop with
                              | none => simp [hPop] at hRunL
                              | some pr =>
                                  rcases pr with ⟨restStk, cond⟩
                                  have hLaCons : la.stack = cond :: restStk := by
                                    cases hLS : la.stack with
                                    | nil => simp [EvmYul.Stack.pop, hLS] at hPop
                                    | cons hd tl =>
                                        simp [EvmYul.Stack.pop, hLS] at hPop
                                        rcases hPop with ⟨rfl, rfl⟩; rfl
                                  simp only [hPop] at hRunL
                                  cases owner with
                                  | none =>
                                      unfold checkTerm at hTermOk
                                      simp only [decide_eq_true_eq] at hTermOk
                                      split at hRunL
                                      · simp only [Outcome.jump.injEq] at hRunL
                                        rcases hRunL with ⟨rfl, rfl⟩
                                        rw [hTermOk.2]
                                        exact .topLevel _
                                      · simp only [Outcome.jump.injEq] at hRunL
                                        rcases hRunL with ⟨rfl, rfl⟩
                                        rw [hTermOk.1]
                                        exact .topLevel _
                                  | some op =>
                                      rcases op with ⟨retLbl, above⟩
                                      unfold checkTerm at hTermOk
                                      simp only [decide_eq_true_eq] at hTermOk
                                      rcases hTermOk with ⟨h1Le, hT1, hT2⟩
                                      have hRestF : FramesOnStack program cert (some (retLbl, above - 1)) restStk := by
                                        obtain ⟨top0, tok, callerStack, retc, sites, returnTarget,
                                          hLaEq, hTL, hRI, hFS, hCLe, hCF⟩ := framesOnStack_some_inv hEndReal
                                        rw [hLaCons] at hLaEq
                                        cases top0 with
                                        | nil => simp only [List.length_nil] at hTL; omega
                                        | cons hd0 tl0 =>
                                            simp only [List.cons_append, List.cons.injEq] at hLaEq
                                            rw [hLaEq.2]
                                            exact .inProc (by simp only [List.length_cons] at hTL; omega) hRI hFS hCLe hCF
                                      split at hRunL
                                      · simp only [Outcome.jump.injEq] at hRunL
                                        rcases hRunL with ⟨rfl, rfl⟩
                                        rw [hT2]; exact hRestF
                                      · simp only [Outcome.jump.injEq] at hRunL
                                        rcases hRunL with ⟨rfl, rfl⟩
                                        rw [hT1]; exact hRestF
                          | returnDispatch retc sites =>
                              rw [hbT] at hRunL hTermOk
                              unfold checkTerm at hTermOk
                              simp only [decide_eq_true_eq] at hTermOk
                              rcases hTermOk with ⟨rfl, hRI0⟩
                              obtain ⟨top, tok, callerStack, retc1, sites1, returnTarget,
                                hLaEq, hTL, hRI, hFS, hCLe, hCF⟩ := framesOnStack_some_inv hEndReal
                              have hRIEq : (retc1, sites1) = (retc, sites) :=
                                Option.some.inj (hRI.symm.trans hRI0)
                              rcases Prod.mk.inj hRIEq with ⟨hR1, hS1⟩
                              subst retc1; subst sites1
                              cases hD : b.output.returnTokenDepth? with
                              | none => simp [TypedCfg.Block.runTerm, hD] at hRunL
                              | some depth =>
                                  by_cases hNe : depth ≠ retc
                                  · simp [TypedCfg.Block.runTerm, hD, hNe] at hRunL
                                  · have hDEq : depth = retc := Classical.not_not.mp hNe
                                    rw [hDEq] at hD
                                    have hGet : la.stack[retc]? = some tok := by
                                      rw [hLaEq, List.getElem?_append_right (by omega)]
                                      simp [hTL]
                                    have hErase : la.stack.eraseIdx retc = top ++ callerStack := by
                                      rw [hLaEq, ← hTL]
                                      exact Preservation.List.eraseIdx_append_at_length top callerStack tok
                                    simp only [TypedCfg.Block.runTerm, hD, ne_eq, not_true_eq_false,
                                      ↓reduceIte, hGet, hFS, Outcome.jump.injEq] at hRunL
                                    rcases hRunL with ⟨rfl, rfl⟩
                                    rw [hErase]
                                    exact framesOnStack_after_return hTL hCLe hCF
                          | halt _ | invalid =>
                              rw [hbT] at hRunL; simp [TypedCfg.Block.runTerm] at hRunL

theorem openStep_rewriteWithCert_congr
    {program : Program} {cert : Cert} {label : Label}
    {st1 st2 : EVMState}
    (hCert : checkCert program cert = true)
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hTypedNext : (rewriteWithCert program cert).WellTyped)
    (hStep : RetStepRel program cert label st1 st2) :
    Simulation.Interaction.Rel (RetOutcomeRel program cert)
      (InteractionSemantics.Program.openStep program label st1)
      (InteractionSemantics.Program.openStep (rewriteWithCert program cert) label st2) := by
  rcases hStep with ⟨hSame, hFrames⟩
  unfold InteractionSemantics.Program.openStep Control.Program.step
  rw [findBlock?_rewriteWithCert]
  cases hFind : program.findBlock? label with
  | none =>
      simp only [Option.map_none]
      exact .done (Or.inr ⟨.ok (.invalid hSame), by simp⟩)
  | some b =>
      simp only [Option.map_some]
      have hbMem : b ∈ program.blocks := List.mem_of_find?_eq_some hFind
      have hbLbl : b.label = label := by
        unfold Program.findBlock? at hFind
        have := List.find?_some hFind; simpa using this
      have hbTyped : b.WellTyped program :=
        (List.forall_iff_forall_mem.mp hTyped.2.1) b hbMem
      have hbPC : b.ProgramCounterIndependent :=
        (List.forall_iff_forall_mem.mp hIndependent) b hbMem
      have hbCheck : checkBlock program cert b = true := by
        unfold checkCert at hCert
        simp only [Bool.and_eq_true, List.all_eq_true] at hCert
        exact hCert.2 b hbMem
      unfold checkBlock at hbCheck
      dsimp only at hbCheck
      cases hAbsRun :
          runAbsBody? program (calleeHintOf cert b.term) b.body
            (.normal (certLookup cert b.label)) with
      | none => rw [hAbsRun] at hbCheck; simp at hbCheck
      | some endSt =>
          rw [hAbsRun] at hbCheck
          have hInitReal :
              AbsRealized program cert (.normal (certLookup cert b.label)) st1.stack := by
            rw [hbLbl]; exact hFrames
          have hBodyAll :=
            openRunBody_preserves_absRealized b.body hbTyped.1 hAbsRun hInitReal
          have hBodyRel :=
            InteractionCongruence.Block.openRunBody_runtimeRel hbTyped.1 hbPC hSame
          have hBodyComb := rel_and_allDone_left hBodyRel hBodyAll
          unfold editRetBlock
          cases hSpec : specializeBlock? program cert b with
          | none =>
              simp only [Option.getD_none]
              unfold Control.Block.run
              rw [show Control.Block.runBody Instr.openRunState = Block.openRunBody from rfl]
              simp only [Bind.bind]
              refine Simulation.Interaction.Rel.bind_custom hBodyComb ?_
              intro _ _ ⟨hAllL, hRelLR⟩
              cases hRelLR with
              | error hErr => exact .done (Or.inr ⟨.error hErr, by simp⟩)
              | ok hOk =>
                  rename_i lp rp
                  rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
                  rcases hOk with ⟨hS, hLS, hRS⟩
                  rcases hAllL with ⟨_, hEndReal⟩
                  change SameRuntimeData la ra at hS
                  change ls = b.output at hLS; change rs = b.output at hRS
                  subst ls; subst rs
                  dsimp only
                  simp only [↓reduceIte]
                  exact unedited_term_congr hbCheck hEndReal hS
          | some b' =>
              simp only [Option.getD_some]
              -- `b'` is a specialized `N = 1` or `N = 2` return-dispatch block!
              have hb'Mem : b' ∈ (rewriteWithCert program cert).blocks := by
                rw [rewriteWithCert, List.mem_map]
                exact ⟨b, hbMem, by simp [editRetBlock, hSpec]⟩
              have hb'Typed : b'.WellTyped (rewriteWithCert program cert) :=
                (List.forall_iff_forall_mem.mp hTypedNext.2.1) b' hb'Mem
              unfold specializeBlock? at hSpec
              cases hbTerm : b.term with
              | returnDispatch retc sites =>
                  rw [hbTerm] at hSpec hbCheck
                  dsimp only at hSpec
                  by_cases hG : certLookup cert b.label = some (b.label, retc) ∧
                      retDispatchInfo? program b.label = some (retc, sites) ∧ retc ≤ 16
                  · rw [if_pos hG] at hSpec
                    rcases hG with ⟨hCertB, hRIB, hRetc16⟩
                    -- Extract `b.output.returnTokenDepth? = some retc` and `Nodup` from `hRIB` + `hFind`
                    have hDepthAndNodup :
                        b.output.returnTokenDepth? = some retc ∧
                          (sites.map ReturnSite.token).Nodup := by
                      unfold retDispatchInfo? at hRIB
                      rw [hbLbl, hFind] at hRIB
                      simp only [Bind.bind, Option.bind, hbTerm] at hRIB
                      split at hRIB
                      · rename_i hDN; exact hDN
                      · simp at hRIB
                    rcases hDepthAndNodup with ⟨hOutDepth, hNodup⟩
                    -- From `hbCheck : checkTerm program cert b.label endSt (.returnDispatch retc sites) = true`,
                    -- `endSt` MUST be `.normal (some (b.label, retc))`!
                    have hEndEq : endSt = .normal (some (b.label, retc)) := by
                      cases endSt with
                      | calling _ _ _ _ _ _ => simp [checkTerm] at hbCheck
                      | normal ow =>
                          unfold checkTerm at hbCheck
                          simp only [decide_eq_true_eq] at hbCheck
                          rw [hbCheck.1]
                    subst endSt
                    unfold Control.Block.run
                    rw [show Control.Block.runBody Instr.openRunState = Block.openRunBody from rfl]
                    cases hSites : sites with
                    | nil => rw [hSites] at hSpec; simp at hSpec
                    | cons s0 rest1 =>
                        rw [hSites] at hSpec
                        cases rest1 with
                        | nil =>
                            -- N = 1 (`sites = [s0]`)
                            simp only [Option.some.injEq] at hSpec
                            subst b'
                            have hBT' := hb'Typed.1
                            dsimp only at hBT' ⊢
                            rw [List.append_assoc, List.append_assoc] at hBT' ⊢
                            rw [MetadataStrip.bodyType?_append, hbTyped.1, Option.bind_some] at hBT'
                            simp only [Bind.bind, hbTerm, hSites]
                            rw [openRunBody_append, Simulation.Interaction.bind_assoc]
                            refine Simulation.Interaction.Rel.bind_custom hBodyComb ?_
                            intro _ _ ⟨hAllL, hRelLR⟩
                            cases hRelLR with
                            | error hErr => exact .done (Or.inr ⟨.error hErr, by simp⟩)
                            | ok hOk =>
                                rename_i lp rp
                                rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
                                rcases hOk with ⟨hS, hLS, hRS⟩
                                rcases hAllL with ⟨_, hEndReal⟩
                                change SameRuntimeData la ra at hS
                                change ls = b.output at hLS; change rs = b.output at hRS
                                subst ls; subst rs
                                dsimp only
                                obtain ⟨top, tok, callerStack, retc1, sites1, returnTarget,
                                  hLaEq, hTL, hRI, hFS, hCLe, hCF⟩ := framesOnStack_some_inv hEndReal
                                have hRIEq : (retc1, sites1) = (retc, [s0]) := by
                                  rw [hSites] at hRIB
                                  exact Option.some.inj (hRI.symm.trans hRIB)
                                rcases Prod.mk.inj hRIEq with ⟨hR1, hS1⟩
                                subst retc1; subst sites1
                                have hTokEq : tok = s0.token ∧ returnTarget = s0.target := by
                                  unfold Block.ReturnSite.findTarget? at hFS
                                  by_cases hEqT : s0.token = tok
                                  · simp [hEqT] at hFS; exact ⟨hEqT.symm, hFS.symm⟩
                                  · simp [Block.ReturnSite.findTarget?, hEqT] at hFS
                                rcases hTokEq with ⟨rfl, rfl⟩
                                -- Run `liftCfg top.length` on `ra`
                                have hRaStk : ra.stack = top ++ s0.token :: callerStack :=
                                  (SameRuntimeData.stack_eq hS).symm.trans hLaEq
                                have hRetcEq : retc = top.length := hTL.symm
                                subst retc
                                rw [MetadataStrip.bodyType?_append] at hBT'
                                cases hLiftT : Block.bodyType? (liftCfg top.length) b.output with
                                | none => simp [hLiftT] at hBT'
                                | some sLifted =>
                                    rw [hLiftT, Option.bind_some] at hBT'
                                    cases hPopT : Instr.type? .pop sLifted with
                                    | none => simp [Block.bodyType?, hPopT] at hBT'
                                    | some sPopped =>
                                        have hFootT : Block.bodyType?
                                            (MetadataStrip.footerFor (b.output.erase top.length))
                                            sPopped = some (b.output.erase top.length) := by
                                          simpa [Block.bodyType?, hPopT] using hBT'
                                        obtain ⟨raLift, hRunLift, hLiftSh, hLiftStk⟩ :=
                                          openRunBody_liftCfg top s0.token callerStack
                                            b.output sLifted ra hRetc16 hLiftT hRaStk
                                        rw [openRunBody_append, hRunLift]
                                        simp only [Simulation.Interaction.bind, List.singleton_append]
                                        let raPop := raLift.replaceStackAndIncrPC (top ++ callerStack) 1
                                        have hPopStep : Assembly.PrimOp.pop.step raLift = .ok raPop := by
                                          rcases raLift with ⟨shL, pcL, stkL, exL⟩
                                          change stkL = s0.token :: (top ++ callerStack) at hLiftStk
                                          subst stkL
                                          rfl
                                        rw [openRunBody_nonprim_cons (by intro op h; cases h)]
                                        simp only [TypedCfg.Instr.runAt, hPopT, Option.elim_some,
                                          Instr.runState, hPopStep, Bind.bind, Except.bind,
                                          Simulation.Interaction.bind]
                                        have hFootLen := footerFor_type_inv hFootT
                                        rw [MetadataStrip.openRunBody_footerFor sPopped
                                          (b.output.erase top.length) raPop hFootLen.1 hFootLen.2]
                                        have hGetL : la.stack[top.length]? = some s0.token := by
                                          rw [hLaEq, List.getElem?_append_right (Nat.le_refl _)]; simp
                                        have hEraseL : la.stack.eraseIdx top.length =
                                            top ++ callerStack := by
                                          rw [hLaEq]
                                          exact Preservation.List.eraseIdx_append_at_length top callerStack s0.token
                                        have hFindS0 : Block.ReturnSite.findTarget? s0.token [s0] = some s0.target := by
                                          simp [Block.ReturnSite.findTarget?]
                                        simp only [Simulation.Interaction.bind, Pure.pure, ↓reduceIte,
                                          TypedCfg.Block.runTermChecked, TypedCfg.Block.runTerm,
                                          hOutDepth, ne_eq, not_true_eq_false, hGetL, hFindS0, hEraseL]
                                        refine .done (Or.inl ⟨s0.target,
                                          { la with stack := top ++ callerStack }, raPop, rfl, rfl, ?_, ?_⟩)
                                        · have hLaSh := SameRuntimeData.shared_eq hS
                                          cases la; cases ra
                                          simp [raPop, SameRuntimeData, Assembly.eraseRuntimeControl,
                                            EvmYul.EVM.State.replaceStackAndIncrPC,
                                            EvmYul.EVM.State.incrPC] at hLaSh hLiftSh ⊢
                                          exact hLaSh.trans hLiftSh.symm
                                        · exact framesOnStack_after_return rfl hCLe hCF
                        | cons s1 rest2 =>
                            cases rest2 with
                            | cons _ _ => simp at hSpec
                            | nil =>
                                -- N = 2 (`sites = [s0, s1]`, `s0.token ≠ s1.token`)
                                rw [hSites] at hNodup
                                simp only [List.map_cons, List.nodup_cons, List.mem_singleton] at hNodup
                                have hNe01 : s0.token ≠ s1.token := by simpa using hNodup.1
                                dsimp only at hSpec
                                -- Two N=2 branches (`s1.token = 0` tests `s0.token`, else tests `s1.token`),
                                -- always using non-zero `.push tok_nz :: .prim .eq` so `StackHeadroom`
                                -- constant-folds `EQ` across every call site.
                                let baseOut := b.output.erase retc
                                let condOut : Shape := { baseOut with slots := .word :: baseOut.slots }
                                let zero := EvmYul.UInt256.ofNat 0
                                by_cases hS1Z : s1.token = zero
                                · rw [if_pos hS1Z] at hSpec
                                  simp only [Option.some.injEq] at hSpec
                                  subst b'
                                  have hBT' := hb'Typed.1
                                  dsimp only at hBT' ⊢
                                  rw [List.append_assoc, List.append_assoc] at hBT' ⊢
                                  rw [MetadataStrip.bodyType?_append, hbTyped.1, Option.bind_some] at hBT'
                                  simp only [Bind.bind, hbTerm, hSites]
                                  rw [openRunBody_append, Simulation.Interaction.bind_assoc]
                                  refine Simulation.Interaction.Rel.bind_custom hBodyComb ?_
                                  intro _ _ ⟨hAllL, hRelLR⟩
                                  cases hRelLR with
                                  | error hErr => exact .done (Or.inr ⟨.error hErr, by simp⟩)
                                  | ok hOk =>
                                      rename_i lp rp
                                      rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
                                      rcases hOk with ⟨hS, hLS, hRS⟩
                                      rcases hAllL with ⟨_, hEndReal⟩
                                      change SameRuntimeData la ra at hS
                                      change ls = b.output at hLS; change rs = b.output at hRS
                                      subst ls; subst rs
                                      dsimp only
                                      obtain ⟨top, tok, callerStack, retc1, sites1, returnTarget,
                                        hLaEq, hTL, hRI, hFS, hCLe, hCF⟩ := framesOnStack_some_inv hEndReal
                                      have hRIEq : (retc1, sites1) = (retc, [s0, s1]) := by
                                        rw [hSites] at hRIB
                                        exact Option.some.inj (hRI.symm.trans hRIB)
                                      rcases Prod.mk.inj hRIEq with ⟨_, _⟩; subst retc1; subst sites1
                                      have hRaStk : ra.stack = top ++ tok :: callerStack :=
                                        (SameRuntimeData.stack_eq hS).symm.trans hLaEq
                                      have hRetcEq : retc = top.length := hTL.symm
                                      subst retc
                                      rw [MetadataStrip.bodyType?_append] at hBT'
                                      cases hLiftT : Block.bodyType? (liftCfg top.length) b.output with
                                      | none => simp [hLiftT] at hBT'
                                      | some sLifted =>
                                          rw [hLiftT, Option.bind_some] at hBT'
                                          let sPushed : Shape :=
                                            { sLifted with slots := .literal s0.token :: sLifted.slots }
                                          have hPushT : Instr.type? (.push s0.token) sLifted = some sPushed := rfl
                                          simp only [List.cons_append, List.nil_append,
                                            Block.bodyType?, hPushT, Bind.bind, Option.bind] at hBT'
                                          cases hEqT : Instr.type? (.prim .eq) sPushed with
                                          | none => simp [hEqT] at hBT'
                                          | some sCond =>
                                              have hFootT : Block.bodyType? (MetadataStrip.footerFor condOut) sCond =
                                                  some condOut := by
                                                simpa [Block.bodyType?, hEqT] using hBT'
                                              have hFootLen := footerFor_type_inv hFootT
                                              obtain ⟨raLift, hRunLift, hLiftSh, hLiftStk⟩ :=
                                                openRunBody_liftCfg top tok callerStack
                                                  b.output sLifted ra hRetc16 hLiftT hRaStk
                                              rw [openRunBody_append, hRunLift]
                                              simp only [Simulation.Interaction.bind, List.cons_append, List.nil_append]
                                              rw [openRunBody_push_cons s0.token]
                                              let raPush := raLift.replaceStackAndIncrPC
                                                (raLift.stack.push s0.token) (Assembly.pushPcDelta s0.token)
                                              let condVal := EvmYul.UInt256.eq s0.token tok
                                              let raCond := raPush.replaceStackAndIncrPC
                                                (condVal :: (top ++ callerStack)) 1
                                              have hEqRun :
                                                  InteractionSemantics.Instr.openRunAt (.prim .eq) sPushed raPush =
                                                    .done (.ok (raCond, sCond)) := by
                                                unfold InteractionSemantics.Instr.openRunAt Control.Instr.runAt
                                                rw [hEqT]
                                                dsimp only [raCond, raPush]
                                                rcases raLift with ⟨shL, pcL, stkL, exL⟩
                                                change stkL = tok :: (top ++ callerStack) at hLiftStk
                                                subst stkL
                                                rfl
                                              rw [openRunBody_cons_eq, hEqRun]
                                              simp only [Simulation.Interaction.bind]
                                              rw [MetadataStrip.openRunBody_footerFor sCond condOut raCond
                                                hFootLen.1 hFootLen.2]
                                              dsimp only [condOut, baseOut]
                                              have hGetL : la.stack[top.length]? = some tok := by
                                                rw [hLaEq, List.getElem?_append_right (Nat.le_refl _)]; simp
                                              have hEraseL : la.stack.eraseIdx top.length =
                                                  top ++ callerStack := by
                                                rw [hLaEq]
                                                exact Preservation.List.eraseIdx_append_at_length top callerStack tok
                                              have hLaSh : la.toSharedState = (raCond.toSharedState) := by
                                                have h1 := SameRuntimeData.shared_eq hS
                                                cases la; cases ra
                                                simp [raCond, raPush, EvmYul.EVM.State.replaceStackAndIncrPC,
                                                  EvmYul.EVM.State.incrPC] at h1 hLiftSh ⊢
                                                exact h1.trans hLiftSh.symm
                                              unfold Block.ReturnSite.findTarget? at hFS
                                              by_cases hTok0 : s0.token = tok
                                              · simp only [hTok0, ↓reduceIte, Option.some.injEq] at hFS
                                                subst returnTarget
                                                have hCond1 : condVal ≠ EvmYul.UInt256.ofNat 0 := by
                                                  unfold condVal
                                                  rw [← hTok0]
                                                  exact eq_self_ne_zero s0.token
                                                have hPopCond : raCond.stack.pop = some (top ++ callerStack, condVal) := rfl
                                                simp only [Simulation.Interaction.bind, ↓reduceIte,
                                                  TypedCfg.Block.runTermChecked, TypedCfg.Block.runTerm,
                                                  hOutDepth, ne_eq, not_true_eq_false, hGetL,
                                                  Block.ReturnSite.findTarget?, hTok0, hEraseL,
                                                  hPopCond, hCond1]
                                                exact retRel_jump s0.target
                                                  { la with stack := top ++ callerStack }
                                                  { raCond with stack := top ++ callerStack }
                                                  (sameRuntimeData_of_shared_and_stack hLaSh rfl)
                                                  (framesOnStack_after_return rfl hCLe hCF)
                                              · simp only [hTok0, ↓reduceIte, Block.ReturnSite.findTarget?] at hFS
                                                by_cases hTok1 : s1.token = tok
                                                · simp only [hTok1, ↓reduceIte, Option.some.injEq] at hFS
                                                  subst returnTarget
                                                  have hNeS0 : s0.token ≠ tok := hTok0
                                                  have hCond0 : condVal = EvmYul.UInt256.ofNat 0 := by
                                                    unfold condVal
                                                    simp [EvmYul.UInt256.eq, hNeS0, EvmYul.UInt256.fromBool]
                                                  have hPopCond : raCond.stack.pop = some (top ++ callerStack, condVal) := rfl
                                                  simp only [Simulation.Interaction.bind, ↓reduceIte,
                                                    TypedCfg.Block.runTermChecked, TypedCfg.Block.runTerm,
                                                    hOutDepth, ne_eq, not_true_eq_false, hGetL,
                                                    Block.ReturnSite.findTarget?, hTok0, hTok1, hEraseL,
                                                    hPopCond, hCond0]
                                                  exact retRel_jump s1.target
                                                    { la with stack := top ++ callerStack }
                                                    { raCond with stack := top ++ callerStack }
                                                    (sameRuntimeData_of_shared_and_stack hLaSh rfl)
                                                    (framesOnStack_after_return rfl hCLe hCF)
                                                · simp [Block.ReturnSite.findTarget?, hTok1] at hFS
                                · rw [if_neg hS1Z] at hSpec
                                  simp only [Option.some.injEq] at hSpec
                                  subst b'
                                  have hBT' := hb'Typed.1
                                  dsimp only at hBT' ⊢
                                  rw [List.append_assoc, List.append_assoc] at hBT' ⊢
                                  rw [MetadataStrip.bodyType?_append, hbTyped.1, Option.bind_some] at hBT'
                                  simp only [Bind.bind, hbTerm, hSites]
                                  rw [openRunBody_append, Simulation.Interaction.bind_assoc]
                                  refine Simulation.Interaction.Rel.bind_custom hBodyComb ?_
                                  intro _ _ ⟨hAllL, hRelLR⟩
                                  cases hRelLR with
                                  | error hErr => exact .done (Or.inr ⟨.error hErr, by simp⟩)
                                  | ok hOk =>
                                      rename_i lp rp
                                      rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
                                      rcases hOk with ⟨hS, hLS, hRS⟩
                                      rcases hAllL with ⟨_, hEndReal⟩
                                      change SameRuntimeData la ra at hS
                                      change ls = b.output at hLS; change rs = b.output at hRS
                                      subst ls; subst rs
                                      dsimp only
                                      obtain ⟨top, tok, callerStack, retc1, sites1, returnTarget,
                                        hLaEq, hTL, hRI, hFS, hCLe, hCF⟩ := framesOnStack_some_inv hEndReal
                                      have hRIEq : (retc1, sites1) = (retc, [s0, s1]) := by
                                        rw [hSites] at hRIB
                                        exact Option.some.inj (hRI.symm.trans hRIB)
                                      rcases Prod.mk.inj hRIEq with ⟨_, _⟩; subst retc1; subst sites1
                                      have hRaStk : ra.stack = top ++ tok :: callerStack :=
                                        (SameRuntimeData.stack_eq hS).symm.trans hLaEq
                                      have hRetcEq : retc = top.length := hTL.symm
                                      subst retc
                                      rw [MetadataStrip.bodyType?_append] at hBT'
                                      cases hLiftT : Block.bodyType? (liftCfg top.length) b.output with
                                      | none => simp [hLiftT] at hBT'
                                      | some sLifted =>
                                          rw [hLiftT, Option.bind_some] at hBT'
                                          let sPushed : Shape :=
                                            { sLifted with slots := .literal s1.token :: sLifted.slots }
                                          have hPushT : Instr.type? (.push s1.token) sLifted = some sPushed := rfl
                                          simp only [List.cons_append, List.nil_append,
                                            Block.bodyType?, hPushT, Bind.bind, Option.bind] at hBT'
                                          cases hEqT : Instr.type? (.prim .eq) sPushed with
                                          | none => simp [hEqT] at hBT'
                                          | some sCond =>
                                              have hFootT : Block.bodyType? (MetadataStrip.footerFor condOut) sCond =
                                                  some condOut := by
                                                simpa [Block.bodyType?, hEqT] using hBT'
                                              have hFootLen := footerFor_type_inv hFootT
                                              obtain ⟨raLift, hRunLift, hLiftSh, hLiftStk⟩ :=
                                                openRunBody_liftCfg top tok callerStack
                                                  b.output sLifted ra hRetc16 hLiftT hRaStk
                                              rw [openRunBody_append, hRunLift]
                                              simp only [Simulation.Interaction.bind, List.cons_append, List.nil_append]
                                              rw [openRunBody_push_cons s1.token]
                                              let raPush := raLift.replaceStackAndIncrPC
                                                (raLift.stack.push s1.token) (Assembly.pushPcDelta s1.token)
                                              let condVal := EvmYul.UInt256.eq s1.token tok
                                              let raCond := raPush.replaceStackAndIncrPC
                                                (condVal :: (top ++ callerStack)) 1
                                              have hEqRun :
                                                  InteractionSemantics.Instr.openRunAt (.prim .eq) sPushed raPush =
                                                    .done (.ok (raCond, sCond)) := by
                                                unfold InteractionSemantics.Instr.openRunAt Control.Instr.runAt
                                                rw [hEqT]
                                                dsimp only [raCond, raPush]
                                                rcases raLift with ⟨shL, pcL, stkL, exL⟩
                                                change stkL = tok :: (top ++ callerStack) at hLiftStk
                                                subst stkL
                                                rfl
                                              rw [openRunBody_cons_eq, hEqRun]
                                              simp only [Simulation.Interaction.bind]
                                              rw [MetadataStrip.openRunBody_footerFor sCond condOut raCond
                                                hFootLen.1 hFootLen.2]
                                              dsimp only [condOut, baseOut]
                                              have hGetL : la.stack[top.length]? = some tok := by
                                                rw [hLaEq, List.getElem?_append_right (Nat.le_refl _)]; simp
                                              have hEraseL : la.stack.eraseIdx top.length =
                                                  top ++ callerStack := by
                                                rw [hLaEq]
                                                exact Preservation.List.eraseIdx_append_at_length top callerStack tok
                                              have hLaSh : la.toSharedState = (raCond.toSharedState) := by
                                                have h1 := SameRuntimeData.shared_eq hS
                                                cases la; cases ra
                                                simp [raCond, raPush, EvmYul.EVM.State.replaceStackAndIncrPC,
                                                  EvmYul.EVM.State.incrPC] at h1 hLiftSh ⊢
                                                exact h1.trans hLiftSh.symm
                                              unfold Block.ReturnSite.findTarget? at hFS
                                              by_cases hTok0 : s0.token = tok
                                              · simp only [hTok0, ↓reduceIte, Option.some.injEq] at hFS
                                                subst returnTarget
                                                have hNeS1 : s1.token ≠ tok := by
                                                  rw [← hTok0]; exact Ne.symm hNe01
                                                have hCond0 : condVal = EvmYul.UInt256.ofNat 0 := by
                                                  unfold condVal
                                                  simp [EvmYul.UInt256.eq, hNeS1, EvmYul.UInt256.fromBool]
                                                have hPopCond : raCond.stack.pop = some (top ++ callerStack, condVal) := rfl
                                                simp only [Simulation.Interaction.bind, ↓reduceIte,
                                                  TypedCfg.Block.runTermChecked, TypedCfg.Block.runTerm,
                                                  hOutDepth, ne_eq, not_true_eq_false, hGetL,
                                                  Block.ReturnSite.findTarget?, hTok0, hEraseL,
                                                  hPopCond, hCond0]
                                                exact retRel_jump s0.target
                                                  { la with stack := top ++ callerStack }
                                                  { raCond with stack := top ++ callerStack }
                                                  (sameRuntimeData_of_shared_and_stack hLaSh rfl)
                                                  (framesOnStack_after_return rfl hCLe hCF)
                                              · simp only [hTok0, ↓reduceIte, Block.ReturnSite.findTarget?] at hFS
                                                by_cases hTok1 : s1.token = tok
                                                · simp only [hTok1, ↓reduceIte, Option.some.injEq] at hFS
                                                  subst returnTarget
                                                  have hCond1 : condVal ≠ EvmYul.UInt256.ofNat 0 := by
                                                    unfold condVal
                                                    rw [← hTok1]
                                                    exact eq_self_ne_zero s1.token
                                                  have hPopCond : raCond.stack.pop = some (top ++ callerStack, condVal) := rfl
                                                  simp only [Simulation.Interaction.bind, ↓reduceIte,
                                                    TypedCfg.Block.runTermChecked, TypedCfg.Block.runTerm,
                                                    hOutDepth, ne_eq, not_true_eq_false, hGetL,
                                                    Block.ReturnSite.findTarget?, hTok0, hTok1, hEraseL,
                                                    hPopCond, hCond1]
                                                  exact retRel_jump s1.target
                                                    { la with stack := top ++ callerStack }
                                                    { raCond with stack := top ++ callerStack }
                                                    (sameRuntimeData_of_shared_and_stack hLaSh rfl)
                                                    (framesOnStack_after_return rfl hCLe hCF)
                                                · simp [Block.ReturnSite.findTarget?, hTok1] at hFS
                  · rw [if_neg hG] at hSpec; simp at hSpec
              | _ => rw [hbTerm] at hSpec; simp at hSpec

/-! ## 7. Top-Level `optimizeProgram` Step Relation & Congruence -/

def OptimizeStepRel (program : Program) (label : Label) (st1 st2 : EVMState) : Prop :=
  let cert := solveCert program
  if hasSmallReturnDispatch program &&
      (checkCert program cert &&
        ((rewriteWithCert program cert).wellTyped? &&
          (rewriteWithCert program cert).programCounterIndependent?)) then
    RetStepRel program cert label st1 st2
  else
    SameRuntimeData st1 st2

theorem optimizeStepRel_entry (program : Program) (st : EVMState) :
    OptimizeStepRel program program.entry st st := by
  unfold OptimizeStepRel
  dsimp only
  by_cases hG :
      (hasSmallReturnDispatch program &&
        (checkCert program (solveCert program) &&
          ((rewriteWithCert program (solveCert program)).wellTyped? &&
            (rewriteWithCert program (solveCert program)).programCounterIndependent?))) = true
  · rw [if_pos hG]
    exact retStepRel_entry ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hG).2).1 st
  · rw [if_neg hG]
    exact SameRuntimeData.refl st

def OptimizeOutcomeRel (program : Program) :
    Except EVMException Outcome → Except EVMException Outcome → Prop :=
  fun o1 o2 =>
    (∃ next s1 s2,
      o1 = .ok (.jump next s1) ∧
      o2 = .ok (.jump next s2) ∧
      OptimizeStepRel program next s1 s2) ∨
    (InteractionCongruence.Block.RuntimeOutcomeRel o1 o2 ∧
      ∀ next s, o1 ≠ .ok (.jump next s))

theorem openStep_optimizeProgram_congr
    {program : Program} {label : Label} {st1 st2 : EVMState}
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hStep : OptimizeStepRel program label st1 st2) :
    Simulation.Interaction.Rel (OptimizeOutcomeRel program)
      (InteractionSemantics.Program.openStep program label st1)
      (InteractionSemantics.Program.openStep (optimizeProgram program) label st2) := by
  unfold OptimizeStepRel at hStep
  unfold optimizeProgram
  dsimp only at hStep ⊢
  by_cases hH : hasSmallReturnDispatch program = true
  · rw [if_pos hH]
    by_cases hC : checkCert program (solveCert program) = true
    · rw [if_pos hC]
      by_cases hW :
          ((rewriteWithCert program (solveCert program)).wellTyped? &&
            (rewriteWithCert program (solveCert program)).programCounterIndependent?) = true
      · rw [if_pos hW]
        have hAll :
            (hasSmallReturnDispatch program &&
              (checkCert program (solveCert program) &&
                ((rewriteWithCert program (solveCert program)).wellTyped? &&
                  (rewriteWithCert program (solveCert program)).programCounterIndependent?))) = true := by
          simp [hH, hC, hW]
        rw [if_pos hAll] at hStep
        have hNextWT : (rewriteWithCert program (solveCert program)).WellTyped :=
          Program.wellTyped_of_check ((Bool.and_eq_true _ _).mp hW).1
        rw [BlockReorder.openStep_reorderProgram _ hNextWT.1]
        refine Simulation.Interaction.Rel.mono
          (openStep_rewriteWithCert_congr hC hTyped hIndependent hNextWT hStep) ?_
        intro o1 o2 hO
        rcases hO with ⟨next, s1, s2, h1, h2, hN⟩ | hTerm
        · refine Or.inl ⟨next, s1, s2, h1, h2, ?_⟩
          unfold OptimizeStepRel; dsimp only; rw [if_pos hAll]; exact hN
        · exact Or.inr hTerm
      · rw [if_neg hW]
        have hNotAll :
            ¬((hasSmallReturnDispatch program &&
              (checkCert program (solveCert program) &&
                ((rewriteWithCert program (solveCert program)).wellTyped? &&
                  (rewriteWithCert program (solveCert program)).programCounterIndependent?))) = true) := by
          simp [hH, hC, hW]
        rw [if_neg hNotAll] at hStep
        refine Simulation.Interaction.Rel.mono
          (InteractionCongruence.Program.openStep_runtimeRel hTyped hIndependent hStep) ?_
        intro o1 o2 hR
        cases o1 with
        | error _ => exact Or.inr ⟨hR, by simp⟩
        | ok v1 =>
            cases v1 with
            | jump next s1 =>
                cases hR with
                | ok hOut =>
                    cases hOut with
                    | jump _ hS12 =>
                        rename_i s2
                        refine Or.inl ⟨next, s1, s2, rfl, rfl, ?_⟩
                        unfold OptimizeStepRel; dsimp only; rw [if_neg hNotAll]; exact hS12
            | fallthrough _ | returnDispatch _ | halt _ _ | invalid _ =>
                exact Or.inr ⟨hR, by simp⟩
    · rw [if_neg hC]
      have hNotAll :
          ¬((hasSmallReturnDispatch program &&
            (checkCert program (solveCert program) &&
              ((rewriteWithCert program (solveCert program)).wellTyped? &&
                (rewriteWithCert program (solveCert program)).programCounterIndependent?))) = true) := by
        simp [hH, hC]
      rw [if_neg hNotAll] at hStep
      refine Simulation.Interaction.Rel.mono
        (InteractionCongruence.Program.openStep_runtimeRel hTyped hIndependent hStep) ?_
      intro o1 o2 hR
      cases o1 with
      | error _ => exact Or.inr ⟨hR, by simp⟩
      | ok v1 =>
          cases v1 with
          | jump next s1 =>
              cases hR with
              | ok hOut =>
                  cases hOut with
                  | jump _ hS12 =>
                      rename_i s2
                      refine Or.inl ⟨next, s1, s2, rfl, rfl, ?_⟩
                      unfold OptimizeStepRel; dsimp only; rw [if_neg hNotAll]; exact hS12
          | fallthrough _ | returnDispatch _ | halt _ _ | invalid _ =>
              exact Or.inr ⟨hR, by simp⟩
  · rw [if_neg hH]
    have hNotAll :
        ¬((hasSmallReturnDispatch program &&
          (checkCert program (solveCert program) &&
            ((rewriteWithCert program (solveCert program)).wellTyped? &&
              (rewriteWithCert program (solveCert program)).programCounterIndependent?))) = true) := by
      simp [hH]
    rw [if_neg hNotAll] at hStep
    refine Simulation.Interaction.Rel.mono
      (InteractionCongruence.Program.openStep_runtimeRel hTyped hIndependent hStep) ?_
    intro o1 o2 hR
    cases o1 with
    | error _ => exact Or.inr ⟨hR, by simp⟩
    | ok v1 =>
        cases v1 with
        | jump next s1 =>
            cases hR with
            | ok hOut =>
                cases hOut with
                | jump _ hS12 =>
                    rename_i s2
                    refine Or.inl ⟨next, s1, s2, rfl, rfl, ?_⟩
                    unfold OptimizeStepRel; dsimp only; rw [if_neg hNotAll]; exact hS12
        | fallthrough _ | returnDispatch _ | halt _ _ | invalid _ =>
            exact Or.inr ⟨hR, by simp⟩

end ReturnDispatchOpt
end TypedCfg
end EvmCompiler
