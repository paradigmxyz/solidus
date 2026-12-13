import EvmCompiler.TypedCfg.MetadataStrip
import EvmCompiler.TypedCfg.PeepholeSeamCancel

/-!
# Cross-trampoline `PUSH v ; … ; POP → ε` cancellation

After `Structured.TypedCfgCompiler`, consecutive Yul statements are separated by
1–3 empty single-predecessor trampoline blocks (`body = []` or zero-width
metadata, `term = .jump next`).  Because `VirtualStackCanon` treats `Event.push`
as a block-local observable event, dead Yul zero-initialisations
(`blkA: [..., .push 0] → blkE*: [] → blkB: [.pop, ...]`) survive across block
seams (92 pairs in runtime bytecode alone).

This pass defines a clean single-edge step `seamOnce`:
- **Cancel**: `A[prefA, .push v, meta*] → B[.pop, tailB]` (unique pred `B ≠ entry`)
  drops `.push v` from `A` and `.pop` from `B`.
- **Forward**: `A[prefA, .push v, meta*] → E[meta*]` (unique pred `E ≠ entry`)
  slides `.push v` forward from `A` into `E`, so subsequent iterations reach `B`.

Each iteration is guarded by `wellTyped? && programCounterIndependent?` (fail-open
to the previous valid program) and iterated `k` times (`seamPushPopProgram`).
-/

namespace EvmCompiler
namespace TypedCfg
namespace SeamPushPop

open Assembly (EVMState SameRuntimeData)
open InteractionSemantics
open InteractionCongruence
open Peephole

def isZeroWidthMeta : Instr → Bool
  | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ => true
  | _ => false

theorem isZeroWidthMeta_not_prim {i : Instr} (h : isZeroWidthMeta i = true) :
    ∀ op, i ≠ .prim op := by
  cases i <;> simp [isZeroWidthMeta] at h ⊢

theorem runState_isZeroWidthMeta {i : Instr} (h : isZeroWidthMeta i = true)
    (s : Shape) (st : EVMState) :
    Instr.runState i s st = .ok st := by
  cases i <;> simp [isZeroWidthMeta, Instr.runState] at h ⊢

theorem openRunBody_all_zeroWidthMeta :
    ∀ (ms : List Instr) (s out : Shape) (st : EVMState),
      ms.all isZeroWidthMeta = true →
      Block.bodyType? ms s = some out →
      Block.openRunBody ms s st = .done (.ok (st, out))
  | [], s, out, st, _, hT => by
      simp only [Block.bodyType?, Option.some.injEq] at hT
      subst hT
      rfl
  | m :: rest, s, out, st, hAll, hT => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      cases hHead : m.type? s with
      | none => simp [Block.bodyType?, hHead] at hT
      | some mid =>
          have hRestT : Block.bodyType? rest mid = some out := by
            simpa [Block.bodyType?, hHead] using hT
          rw [openRunBody_nonprim_cons (isZeroWidthMeta_not_prim hAll.1)]
          simp only [TypedCfg.Instr.runAt, hHead, Option.elim_some,
            runState_isZeroWidthMeta hAll.1]
          exact openRunBody_all_zeroWidthMeta rest mid out st hAll.2 hRestT

/-- Split `body` into `(pref, v, metaTail)` such that
`body = pref ++ (.push v :: metaTail)` and `metaTail.all isZeroWidthMeta = true`. -/
def splitTrailingPush? : List Instr → Option (List Instr × Word × List Instr)
  | [] => none
  | i :: rest =>
      match splitTrailingPush? rest with
      | some (pref, v, metaTail) => some (i :: pref, v, metaTail)
      | none =>
          match i with
          | .push v =>
              if rest.all isZeroWidthMeta then
                some ([], v, rest)
              else
                none
          | _ => none

theorem splitTrailingPush?_spec :
    ∀ (body : List Instr) {pref : List Instr} {v : Word} {metaTail : List Instr},
      splitTrailingPush? body = some (pref, v, metaTail) →
      body = pref ++ (.push v :: metaTail) ∧
        metaTail.all isZeroWidthMeta = true
  | [], _, _, _, h => by simp [splitTrailingPush?] at h
  | i :: rest, pref, v, metaTail, h => by
      unfold splitTrailingPush? at h
      cases hRec : splitTrailingPush? rest with
      | some triple =>
          rcases triple with ⟨p0, v0, m0⟩
          rw [hRec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨hEq, hMeta⟩ := splitTrailingPush?_spec rest hRec
          exact ⟨by simp [hEq], hMeta⟩
      | none =>
          rw [hRec] at h
          cases i with
          | push w =>
              by_cases hAll : rest.all isZeroWidthMeta = true
              · simp only [hAll, if_true, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl, rfl⟩
                exact ⟨rfl, hAll⟩
              · simp [hAll] at h
          | _ => simp at h

inductive TargetKind where
  | cancel (tailX : List Instr)
  | forward
  deriving DecidableEq, Repr

structure EdgeSpec where
  srcLabel : Label
  tgtLabel : Label
  prefA : List Instr
  val : Word
  metaA : List Instr
  sMid : Shape
  rawMid : Shape
  kind : TargetKind
  deriving DecidableEq, Repr

def isCandidateTgt (b : Block) : Bool :=
  match b.body with
  | .pop :: _ => true
  | _ => b.body.all isZeroWidthMeta

def rawEdge? (program : Program) (a : Block) : Option EdgeSpec := do
  match a.term with
  | .jump xLabel =>
      let (prefA, v, metaA) ← splitTrailingPush? a.body
      if xLabel ≠ program.entry ∧
          a.label ≠ xLabel ∧
          Peephole.refCount program xLabel = 1 then
        let x ← program.findBlock? xLabel
        let rawMid ← Block.bodyType? prefA a.input
        match x.input.slots with
        | [] => none
        | _ :: restSlots =>
            if rawMid.length = ({ x.input with slots := restSlots } : Shape).length ∧
                rawMid.tail = ({ x.input with slots := restSlots } : Shape).tail ∧
                Shape.compatible { x.input with slots := restSlots }
                  { x.input with slots := restSlots } = true then
              match x.body with
              | .pop :: tailX =>
                  some
                    { srcLabel := a.label
                      tgtLabel := xLabel
                      prefA, val := v, metaA
                      sMid := { x.input with slots := restSlots }
                      rawMid
                      kind := .cancel tailX }
              | _ =>
                  if x.body.all isZeroWidthMeta = true ∧
                      x.output.length = ({ x.input with slots := restSlots } : Shape).length + 1 ∧
                      x.output.tail = ({ x.input with slots := restSlots } : Shape).tail then
                    some
                      { srcLabel := a.label
                        tgtLabel := xLabel
                        prefA, val := v, metaA
                        sMid := { x.input with slots := restSlots }
                        rawMid
                        kind := .forward }
                  else
                    none
            else
              none
      else
        none
  | _ => none

def rawTgt? (program : Program) (b : Block) : Option EdgeSpec :=
  if isCandidateTgt b = true ∧ b.label ≠ program.entry ∧ Peephole.refCount program b.label = 1 then
    match program.blocks.find? (fun a => a.term == Terminator.jump b.label) with
    | some a => rawEdge? program a
    | none => none
  else
    none

def cleanSrc? (program : Program) (a : Block) : Option EdgeSpec :=
  match rawEdge? program a with
  | some spec =>
      if (rawTgt? program a).isNone then
        match program.findBlock? spec.tgtLabel with
        | some x =>
            if (rawEdge? program x).isNone then some spec else none
        | none => none
      else
        none
  | none => none

def cleanTgt? (program : Program) (b : Block) : Option EdgeSpec :=
  if isCandidateTgt b = true ∧ b.label ≠ program.entry ∧ Peephole.refCount program b.label = 1 then
    match program.blocks.find? (fun a => a.term == Terminator.jump b.label) with
    | some a => cleanSrc? program a
    | none => none
  else
    none

def editBlock (program : Program) (b : Block) : Block :=
  match cleanSrc? program b with
  | some spec =>
      { b with
        body := spec.prefA ++ MetadataStrip.footerFor spec.sMid
        output := spec.sMid }
  | none =>
      match cleanTgt? program b with
      | some spec =>
          match spec.kind with
          | .cancel tailX =>
              { b with
                input := spec.sMid
                body := tailX }
          | .forward =>
              { b with
                input := spec.sMid
                body := .push spec.val :: MetadataStrip.footerFor b.output }
      | none => b

def seamOnce (program : Program) : Program :=
  { program with blocks := program.blocks.map (editBlock program) }

@[simp] theorem editBlock_label (p : Program) (b : Block) :
    (editBlock p b).label = b.label := by
  unfold editBlock
  cases h1 : cleanSrc? p b with
  | some _ => simp [h1]
  | none =>
      cases h2 : cleanTgt? p b with
      | none => simp [h1, h2]
      | some sp => cases h3 : sp.kind <;> simp [h1, h2, h3]

@[simp] theorem editBlock_term (p : Program) (b : Block) :
    (editBlock p b).term = b.term := by
  unfold editBlock
  cases h1 : cleanSrc? p b with
  | some _ => simp [h1]
  | none =>
      cases h2 : cleanTgt? p b with
      | none => simp [h1, h2]
      | some sp => cases h3 : sp.kind <;> simp [h1, h2, h3]

@[simp] theorem seamOnce_entry (p : Program) : (seamOnce p).entry = p.entry := rfl
@[simp] theorem seamOnce_blocks (p : Program) :
    (seamOnce p).blocks = p.blocks.map (editBlock p) := rfl

theorem findBlock?_seamOnce (program : Program) (label : Label) :
    (seamOnce program).findBlock? label =
      (program.findBlock? label).map (editBlock program) := by
  simp only [seamOnce, Program.findBlock?]
  induction program.blocks with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.find?_cons, editBlock_label]
      by_cases h : (b.label == label) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, if_false]; exact ih

/-! ## Structural & Disjointness Lemmas for `cleanSrc?` / `cleanTgt?` -/

theorem rawEdge?_parts {program : Program} {a : Block} {spec : EdgeSpec}
    (h : rawEdge? program a = some spec) :
    ∃ x hdSlot restSlots,
      a.term = .jump spec.tgtLabel ∧
      spec.srcLabel = a.label ∧
      spec.tgtLabel ≠ program.entry ∧
      a.label ≠ spec.tgtLabel ∧
      Peephole.refCount program spec.tgtLabel = 1 ∧
      program.findBlock? spec.tgtLabel = some x ∧
      a.body = spec.prefA ++ (.push spec.val :: spec.metaA) ∧
      spec.metaA.all isZeroWidthMeta = true ∧
      Block.bodyType? spec.prefA a.input = some spec.rawMid ∧
      x.input.slots = hdSlot :: restSlots ∧
      spec.sMid = { x.input with slots := restSlots } ∧
      spec.rawMid.length = spec.sMid.length ∧
      spec.rawMid.tail = spec.sMid.tail ∧
      (match spec.kind with
        | .cancel tailX => x.body = .pop :: tailX
        | .forward =>
            x.body.all isZeroWidthMeta = true ∧
              x.output.length = spec.sMid.length + 1 ∧
              x.output.tail = spec.sMid.tail) := by
  unfold rawEdge? at h
  cases hTerm : a.term with
  | jump xLabel =>
      rw [hTerm] at h
      dsimp only at h
      cases hSplit : splitTrailingPush? a.body with
      | none => simp [hSplit] at h
      | some triple =>
          rcases triple with ⟨prefA, v, metaA⟩
          simp only [hSplit, Bind.bind, Option.bind] at h
          by_cases hG1 :
              xLabel ≠ program.entry ∧ a.label ≠ xLabel ∧
                Peephole.refCount program xLabel = 1
          · rw [if_pos hG1] at h
            cases hFindX : program.findBlock? xLabel with
            | none => simp [hFindX] at h
            | some x =>
                simp only [hFindX] at h
                cases hPrefT : Block.bodyType? prefA a.input with
                | none => simp [hPrefT] at h
                | some rawMid =>
                    simp only [hPrefT] at h
                    cases hSlots : x.input.slots with
                    | nil => simp [hSlots] at h
                    | cons hd restSlots =>
                        simp only [hSlots] at h
                        by_cases hG2 :
                            rawMid.length = ({ x.input with slots := restSlots } : Shape).length ∧
                              rawMid.tail = ({ x.input with slots := restSlots } : Shape).tail ∧
                              Shape.compatible { x.input with slots := restSlots }
                                { x.input with slots := restSlots } = true
                        · rw [if_pos hG2] at h
                          obtain ⟨hBodyEq, hMetaAll⟩ := splitTrailingPush?_spec a.body hSplit
                          cases hXBody : x.body with
                          | nil =>
                              rw [hXBody] at h
                              dsimp only at h
                              by_cases hFwd :
                                  ([] : List Instr).all isZeroWidthMeta = true ∧
                                    x.output.length = ({ x.input with slots := restSlots } : Shape).length + 1 ∧
                                    x.output.tail = ({ x.input with slots := restSlots } : Shape).tail
                              · rw [if_pos hFwd] at h
                                simp only [Option.some.injEq] at h
                                cases h
                                exact ⟨x, hd, restSlots, rfl, rfl, hG1.1, hG1.2.1, hG1.2.2,
                                  hFindX, hBodyEq, hMetaAll, hPrefT, hSlots,
                                  rfl, hG2.1, hG2.2.1,
                                  by rw [hXBody]; exact hFwd.1, hFwd.2.1, hFwd.2.2⟩
                              · rw [if_neg hFwd] at h
                                cases h
                          | cons xi xrest =>
                              rw [hXBody] at h
                              cases xi with
                              | pop =>
                                  dsimp only at h
                                  simp only [Option.some.injEq] at h
                                  cases h
                                  exact ⟨x, hd, restSlots, rfl, rfl, hG1.1, hG1.2.1, hG1.2.2,
                                    hFindX, hBodyEq, hMetaAll, hPrefT, hSlots,
                                    rfl, hG2.1, hG2.2.1, hXBody⟩
                              | _ =>
                                  dsimp only at h
                                  split at h
                                  · rename_i hFwd
                                    simp only [Option.some.injEq] at h
                                    cases h
                                    exact ⟨x, hd, restSlots, rfl, rfl, hG1.1, hG1.2.1, hG1.2.2,
                                      hFindX, hBodyEq, hMetaAll, hPrefT, hSlots,
                                      rfl, hG2.1, hG2.2.1,
                                      by rw [hXBody]; exact hFwd.1, hFwd.2.1, hFwd.2.2⟩
                                  · cases h
                        · rw [if_neg hG2] at h
                          cases h
          · rw [if_neg hG1] at h
            cases h
  | _ => simp [hTerm] at h

theorem unique_jump_pred {program : Program} {a c : Block} {L : Label}
    (hRef : Peephole.refCount program L = 1)
    (ha : a ∈ program.blocks) (haTerm : a.term = .jump L)
    (hc : c ∈ program.blocks) (hcMem : L ∈ c.term.targets) :
    c = a := by
  by_contra hNe
  have hLA : L ∈ a.term.targets := by simp [haTerm, Terminator.targets]
  have h2 := Peephole.two_le_refCount hc hcMem ha hLA hNe
  omega

theorem find?_jump_eq_of_unique {program : Program} {a : Block} {L : Label}
    (hRef : Peephole.refCount program L = 1)
    (ha : a ∈ program.blocks) (haTerm : a.term = .jump L) :
    program.blocks.find? (fun b => b.term == Terminator.jump L) = some a := by
  cases hF : program.blocks.find? (fun b => b.term == Terminator.jump L) with
  | none =>
      have hNone := (List.find?_eq_none.mp hF) a ha
      simp [haTerm] at hNone
  | some found =>
      have hMem := List.mem_of_find?_eq_some hF
      have hBeq := List.find?_some hF
      have hTermEq : found.term = .jump L := by simpa using hBeq
      have hLM : L ∈ found.term.targets := by simp [hTermEq, Terminator.targets]
      rw [unique_jump_pred hRef ha haTerm hMem hLM]

theorem cleanSrc?_parts {program : Program} {a : Block} {spec : EdgeSpec}
    (h : cleanSrc? program a = some spec) :
    rawEdge? program a = some spec ∧
      rawTgt? program a = none ∧
      ∃ x, program.findBlock? spec.tgtLabel = some x ∧ rawEdge? program x = none := by
  unfold cleanSrc? at h
  cases hRaw : rawEdge? program a with
  | none => simp [hRaw] at h
  | some sp =>
      rw [hRaw] at h
      cases hRT : rawTgt? program a with
      | some _ => simp [hRT] at h
      | none =>
          simp only [hRT, Option.isNone_none, if_true] at h
          cases hFX : program.findBlock? sp.tgtLabel with
          | none => simp [hFX] at h
          | some x =>
              rw [hFX] at h
              cases hRX : rawEdge? program x with
              | some _ => simp [hRX] at h
              | none =>
                  simp only [hRX, Option.isNone_none, if_true, Option.some.injEq] at h
                  cases h
                  exact ⟨rfl, rfl, x, hFX, hRX⟩

theorem cleanTgt?_of_cleanSrc? {program : Program} {a x : Block} {spec : EdgeSpec}
    (ha : a ∈ program.blocks)
    (hSrc : cleanSrc? program a = some spec)
    (hFindX : program.findBlock? spec.tgtLabel = some x) :
    cleanTgt? program x = some spec ∧ cleanSrc? program x = none := by
  obtain ⟨hRawA, _, x0, hFX0, hRX0⟩ := cleanSrc?_parts hSrc
  have hxEq : x0 = x := Option.some.inj (hFX0.symm.trans hFindX)
  subst x0
  obtain ⟨x1, _, _, hTermA, _, hNeEntry, _, hRef1, hFX1, _, _, _, _, _, _, _, hKindSpec⟩ := rawEdge?_parts hRawA
  have hxEq1 : x1 = x := Option.some.inj (hFX1.symm.trans hFindX)
  subst x1
  have hCandX : isCandidateTgt x = true := by
    unfold isCandidateTgt
    cases hk : spec.kind with
    | cancel tailX => rw [hk] at hKindSpec; rw [hKindSpec]
    | forward =>
        rw [hk] at hKindSpec
        cases hXB : x.body with
        | nil => rfl
        | cons xi xr =>
            cases xi with
            | pop => rfl
            | _ => dsimp only; rw [← hXB]; exact hKindSpec.1
  have hxLbl : x.label = spec.tgtLabel := by
    unfold Program.findBlock? at hFindX
    have := List.find?_some hFindX; simpa using this
  constructor
  · unfold cleanTgt?
    rw [hxLbl, if_pos ⟨hCandX, hNeEntry, hRef1⟩]
    rw [find?_jump_eq_of_unique hRef1 ha hTermA]
    exact hSrc
  · unfold cleanSrc?
    rw [hRX0]

theorem cleanTgt?_none_of_not_cleanSrc_pred {program : Program} {c x : Block} {L : Label}
    (hc : c ∈ program.blocks) (hLC : L ∈ c.term.targets)
    (hNoSrc : cleanSrc? program c = none)
    (hFindX : program.findBlock? L = some x) :
    cleanTgt? program x = none := by
  have hxLbl : x.label = L := by
    unfold Program.findBlock? at hFindX
    have := List.find?_some hFindX; simpa using this
  unfold cleanTgt?
  rw [hxLbl]
  split
  · rename_i hGuard
    cases hF : program.blocks.find? (fun a => a.term == Terminator.jump L) with
    | none => rfl
    | some a =>
        have haMem := List.mem_of_find?_eq_some hF
        have haTerm : a.term = .jump L := by
          have := List.find?_some hF; simpa using this
        have hca := unique_jump_pred hGuard.2.2 haMem haTerm hc hLC
        subst hca
        exact hNoSrc
  · rfl

theorem cleanSrc?_none_of_cleanTgt?_some {program : Program} {b : Block} {spec : EdgeSpec}
    (hTgt : cleanTgt? program b = some spec) :
    cleanSrc? program b = none := by
  unfold cleanTgt? at hTgt
  split at hTgt
  · rename_i hG
    cases hF : program.blocks.find? (fun a => a.term == Terminator.jump b.label) with
    | none => rw [hF] at hTgt; simp at hTgt
    | some a =>
        rw [hF] at hTgt
        have haMem := List.mem_of_find?_eq_some hF
        obtain ⟨hRawA, _, x, hFX, hRX⟩ := cleanSrc?_parts hTgt
        obtain ⟨_, _, _, hTermA, _, _, _, _, _, _⟩ := rawEdge?_parts hRawA
        have haTermB : a.term = .jump b.label := by
          have := List.find?_some hF; simpa using this
        have hLblEq : spec.tgtLabel = b.label := by
          rw [hTermA] at haTermB; exact Terminator.jump.inj haTermB
        rw [hLblEq] at hFX
        -- Could `b` differ from `x`? Under `LabelsUnique` no, or directly via `rawTgt?`:
        -- Even without `LabelsUnique`, `rawTgt? program b` uses the EXACT SAME `find?`!
        have hRawTgtB : rawTgt? program b = some spec := by
          unfold rawTgt?
          rw [if_pos hG]
          simp only [hF]
          exact hRawA
        unfold cleanSrc?
        cases hRB : rawEdge? program b with
        | none => rfl
        | some spB => simp [hRawTgtB]
  · simp at hTgt

/-! ## Runtime Step Relation & Open-Step Congruence -/

def PendingPush (v : Word) (st1 st2 : EVMState) : Prop :=
  SameRuntimeData st1 (st2.replaceStackAndIncrPC (st2.stack.push v) 1)

def SeamStepRel (program : Program) (label : Label) (st1 st2 : EVMState) : Prop :=
  match program.findBlock? label with
  | some b =>
      match cleanTgt? program b with
      | some spec => PendingPush spec.val st1 st2
      | none => SameRuntimeData st1 st2
  | none => SameRuntimeData st1 st2

theorem seamStepRel_entry (program : Program) (st : EVMState) :
    SeamStepRel program program.entry st st := by
  unfold SeamStepRel
  cases hF : program.findBlock? program.entry with
  | none => exact SameRuntimeData.refl st
  | some b =>
      dsimp only
      have hbLbl : b.label = program.entry := by
        unfold Program.findBlock? at hF
        have := List.find?_some hF; simpa using this
      have hNoTgt : cleanTgt? program b = none := by
        unfold cleanTgt?; simp [hbLbl]
      rw [hNoTgt]
      exact SameRuntimeData.refl st

def SeamOutcomeRel (program : Program) :
    Except EVMException Outcome → Except EVMException Outcome → Prop :=
  fun o1 o2 =>
    (∃ next s1 s2,
      o1 = .ok (.jump next s1) ∧
      o2 = .ok (.jump next s2) ∧
      SeamStepRel program next s1 s2) ∨
    (InteractionCongruence.Block.RuntimeOutcomeRel o1 o2 ∧
      ∀ next s, o1 ≠ .ok (.jump next s))

theorem runTerm_jump_mem_targets {shape : Shape} {term : Terminator}
    {st s1 : EVMState} {next : Label}
    (h : TypedCfg.Block.runTerm shape term st = .jump next s1) :
    next ∈ term.targets := by
  cases term with
  | fallthrough tgt =>
      simp [TypedCfg.Block.runTerm, Terminator.targets] at h ⊢
      exact h.1.symm
  | jump tgt =>
      simp [TypedCfg.Block.runTerm, Terminator.targets] at h ⊢
      exact h.1.symm
  | jumpi tgt ft =>
      unfold TypedCfg.Block.runTerm at h
      cases hPop : st.stack.pop with
      | none => simp [hPop] at h
      | some pr =>
          simp only [hPop] at h
          split at h
          · simp only [Outcome.jump.injEq] at h
            simp [Terminator.targets, h.1.symm]
          · simp only [Outcome.jump.injEq] at h
            simp [Terminator.targets, h.1.symm]
  | returnDispatch rc sites =>
      unfold TypedCfg.Block.runTerm at h
      cases hD : shape.returnTokenDepth? with
      | none => simp [hD] at h
      | some depth =>
          simp only [hD] at h
          split at h
          · simp at h
          · cases hG : st.stack[depth]? with
            | none => simp [hG] at h
            | some tok =>
                simp only [hG] at h
                cases hFT : TypedCfg.Block.ReturnSite.findTarget? tok sites with
                | none => simp [hFT] at h
                | some tgt =>
                    simp only [hFT, Outcome.jump.injEq] at h
                    obtain ⟨site, hSiteMem, hSiteTgt⟩ :=
                      TypedCfg.Block.ReturnSite.mem_of_findTarget?_eq_some hFT
                    rw [← h.1, ← hSiteTgt]
                    exact List.mem_map.mpr ⟨site, hSiteMem, rfl⟩
  | halt _ | invalid =>
      simp [TypedCfg.Block.runTerm] at h

theorem match_except_pure_throw_eq_done (r : Except EVMException Outcome) :
    (match r with | .ok o => pure o | .error e => throw e :
      Simulation.Interaction EVMException Outcome) = .done r := by
  cases r <;> rfl

theorem finish_non_target_outcome {program : Program} {b : Block}
    (hbMem : b ∈ program.blocks)
    (hNoSrc : cleanSrc? program b = none)
    {la ra : EVMState} (hSame : SameRuntimeData la ra) :
    Simulation.Interaction.Rel (SeamOutcomeRel program)
      (match TypedCfg.Block.runTermChecked b.output b.term la with
        | .ok o => pure o | .error e => throw e)
      (match TypedCfg.Block.runTermChecked b.output b.term ra with
        | .ok o => pure o | .error e => throw e) := by
  rw [match_except_pure_throw_eq_done, match_except_pure_throw_eq_done]
  have hTerm := InteractionCongruence.Block.runTermChecked_runtimeRel
    (shape := b.output) (term := b.term) hSame
  refine .done ?_
  cases hL : TypedCfg.Block.runTermChecked b.output b.term la with
  | error e1 =>
      rw [hL] at hTerm
      exact Or.inr ⟨hTerm, by simp⟩
  | ok o1 =>
      rw [hL] at hTerm
      cases o1 with
      | jump next s1 =>
          have hRunL := TypedCfg.Block.runTerm_eq_of_runTermChecked_eq_ok hL
          have hMemTgt : next ∈ b.term.targets := runTerm_jump_mem_targets hRunL
          cases hR : TypedCfg.Block.runTermChecked b.output b.term ra with
          | error e2 => rw [hR] at hTerm; cases hTerm
          | ok o2 =>
              rw [hR] at hTerm
              cases hTerm with
              | ok hOut =>
                  cases hOut with
                  | jump _ hS12 =>
                      rename_i s2
                      refine Or.inl ⟨next, s1, s2, rfl, rfl, ?_⟩
                      unfold SeamStepRel
                      cases hFX : program.findBlock? next with
                      | none => exact hS12
                      | some x =>
                          simp only [hFX]
                          rw [cleanTgt?_none_of_not_cleanSrc_pred hbMem hMemTgt hNoSrc hFX]
                          exact hS12
      | fallthrough s1 => exact Or.inr ⟨hTerm, by simp⟩
      | returnDispatch s1 => exact Or.inr ⟨hTerm, by simp⟩
      | halt k s1 => exact Or.inr ⟨hTerm, by simp⟩
      | invalid s1 => exact Or.inr ⟨hTerm, by simp⟩

theorem forall_pcIndependent_of_append_left {l1 l2 : List Instr}
    (h : (l1 ++ l2).Forall Instr.ProgramCounterIndependent) :
    l1.Forall Instr.ProgramCounterIndependent := by
  rw [List.forall_iff_forall_mem] at h ⊢
  intro x hx
  exact h x (List.mem_append_left l2 hx)

theorem openStep_seamOnce_congr
    {program : Program} {label : Label}
    {st1 st2 : EVMState}
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hStep : SeamStepRel program label st1 st2) :
    Simulation.Interaction.Rel (SeamOutcomeRel program)
      (InteractionSemantics.Program.openStep program label st1)
      (InteractionSemantics.Program.openStep (seamOnce program) label st2) := by
  unfold InteractionSemantics.Program.openStep Control.Program.step
  rw [findBlock?_seamOnce]
  unfold SeamStepRel at hStep
  cases hFind : program.findBlock? label with
  | none =>
      rw [hFind] at hStep
      simp only [Option.map_none]
      exact .done (Or.inr ⟨.ok (.invalid hStep), by simp⟩)
  | some b =>
      rw [hFind] at hStep
      dsimp only at hStep
      simp only [Option.map_some]
      have hbMem : b ∈ program.blocks := List.mem_of_find?_eq_some hFind
      have hbTyped : b.WellTyped program :=
        (List.forall_iff_forall_mem.mp hTyped.2.1) b hbMem
      have hbPC : b.ProgramCounterIndependent :=
        (List.forall_iff_forall_mem.mp hIndependent) b hbMem
      unfold editBlock
      cases hSrc : cleanSrc? program b with
      | some spec =>
          -- `b` is a clean source, so `cleanTgt? program b = none`, meaning `hStep : SameRuntimeData st1 st2`
          have hNoTgt : cleanTgt? program b = none := by
            by_cases hT : (cleanTgt? program b).isSome
            · obtain ⟨spT, hspT⟩ := Option.isSome_iff_exists.mp hT
              have hNone := cleanSrc?_none_of_cleanTgt?_some hspT
              rw [hSrc] at hNone; simp at hNone
            · exact Option.not_isSome_iff_eq_none.mp hT
          rw [hNoTgt] at hStep
          obtain ⟨hRaw, _, x, hFX, _⟩ := cleanSrc?_parts hSrc
          obtain ⟨x1, _, restSlots, hTermB, _, _, _, _, _, hBodyB, hMetaA,
            hPrefT, _, _, hRawLen, hRawTail, _⟩ := rawEdge?_parts hRaw
          have hPrefPC : spec.prefA.Forall Instr.ProgramCounterIndependent := by
            unfold Block.ProgramCounterIndependent at hbPC
            rw [hBodyB] at hbPC
            exact forall_pcIndependent_of_append_left hbPC
          have hPrefRel :=
            InteractionCongruence.Block.openRunBody_runtimeRel
              hPrefT hPrefPC hStep
          have hTailType :
              Block.bodyType? (.push spec.val :: spec.metaA) spec.rawMid =
                some b.output := by
            have hBT := hbTyped.1
            rw [hBodyB, MetadataStrip.bodyType?_append, hPrefT] at hBT
            simpa using hBT
          have hMetaType :
              Block.bodyType? spec.metaA
                { spec.rawMid with slots := .literal spec.val :: spec.rawMid.slots } =
                some b.output := by
            simpa [Block.bodyType?, Instr.type?] using hTailType
          dsimp only
          unfold Control.Block.run
          rw [show Control.Block.runBody Instr.openRunState = Block.openRunBody from rfl]
          simp only [hBodyB, hTermB, Bind.bind]
          rw [openRunBody_append, openRunBody_append,
            Simulation.Interaction.bind_assoc, Simulation.Interaction.bind_assoc]
          refine Simulation.Interaction.Rel.bind_custom hPrefRel ?_
          intro _ _ hP
          cases hP with
          | error hErr => exact .done (Or.inr ⟨.error hErr, by simp⟩)
          | ok hOk =>
              rename_i lp rp
              rcases lp with ⟨mid1, ls⟩; rcases rp with ⟨mid2, rs⟩
              rcases hOk with ⟨hMidSame, hLS, hRS⟩
              change SameRuntimeData mid1 mid2 at hMidSame
              change ls = spec.rawMid at hLS; change rs = spec.rawMid at hRS
              subst ls; subst rs
              dsimp only
              rw [openRunBody_push_cons spec.val spec.metaA spec.rawMid mid1]
              let mid1' := mid1.replaceStackAndIncrPC (mid1.stack.push spec.val)
                (Assembly.pushPcDelta spec.val)
              rw [openRunBody_all_zeroWidthMeta spec.metaA _ b.output mid1' hMetaA hMetaType]
              rw [MetadataStrip.openRunBody_footerFor spec.rawMid spec.sMid mid2 hRawLen hRawTail]
              simp only [Simulation.Interaction.bind, Pure.pure, ↓reduceIte,
                TypedCfg.Block.runTermChecked, TypedCfg.Block.runTerm]
              refine .done (Or.inl ⟨spec.tgtLabel, mid1', mid2, rfl, rfl, ?_⟩)
              unfold SeamStepRel
              rw [hFX]
              dsimp only
              rw [(cleanTgt?_of_cleanSrc? hbMem hSrc hFX).1]
              unfold PendingPush
              have hStkEq := SameRuntimeData.stack_eq hMidSame
              rcases mid1 with ⟨sh1, pc1, stk1, ex1⟩
              rcases mid2 with ⟨sh2, pc2, stk2, ex2⟩
              change stk1 = stk2 at hStkEq
              subst stk2
              have hShEq : sh1 = sh2 := by
                simpa [SameRuntimeData, Assembly.eraseRuntimeControl] using
                  congrArg EvmYul.EVM.State.toSharedState hMidSame
              subst sh2
              simp [mid1', SameRuntimeData, Assembly.eraseRuntimeControl,
                EvmYul.EVM.State.replaceStackAndIncrPC, EvmYul.EVM.State.incrPC,
                EvmYul.Stack.push]
      | none =>
          cases hTgt : cleanTgt? program b with
          | none =>
              rw [hTgt] at hStep
              have hBodyRel :=
                InteractionCongruence.Block.openRunBody_runtimeRel
                  hbTyped.1 hbPC hStep
              dsimp only
              unfold Control.Block.run
              rw [show Control.Block.runBody Instr.openRunState = Block.openRunBody from rfl]
              refine Simulation.Interaction.Rel.bind_custom hBodyRel ?_
              intro _ _ hP
              cases hP with
              | error hErr => exact .done (Or.inr ⟨.error hErr, by simp⟩)
              | ok hOk =>
                  rename_i lp rp
                  rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
                  rcases hOk with ⟨hS, hLS, hRS⟩
                  change SameRuntimeData la ra at hS
                  change ls = b.output at hLS; change rs = b.output at hRS
                  subst ls; subst rs
                  dsimp only
                  simp only [↓reduceIte]
                  exact finish_non_target_outcome hbMem hSrc hS
          | some spec =>
              rw [hTgt] at hStep
              dsimp only at hStep
              have hbLbl : b.label = label := by
                unfold Program.findBlock? at hFind
                have := List.find?_some hFind; simpa using this
              have hTgtUnf := hTgt
              unfold cleanTgt? at hTgtUnf
              split at hTgtUnf
              · cases hFA : program.blocks.find? (fun a => a.term == Terminator.jump b.label) with
                | none => rw [hFA] at hTgtUnf; simp at hTgtUnf
                | some a =>
                    rw [hFA] at hTgtUnf
                    have haTermB : a.term = .jump b.label := by
                      have := List.find?_some hFA; simpa using this
                    obtain ⟨hRawA, _, _⟩ := cleanSrc?_parts hTgtUnf
                    obtain ⟨x, hdSlot, restSlots, hTermA, _, _, _, _, hFX, _, _, _,
                      hXSlots, hsMidEq, _, _, hKindSpec⟩ := rawEdge?_parts hRawA
                    have hTgtLbl : spec.tgtLabel = label := by
                      rw [hTermA] at haTermB
                      exact (Terminator.jump.inj haTermB).trans hbLbl
                    rw [hTgtLbl, hFind] at hFX
                    have hxb : x = b := Option.some.inj hFX.symm
                    subst x
                    -- Extract `st1.stack = spec.val :: st2.stack` and `st1.toSharedState = st2.toSharedState`
                    have hStk1 : st1.stack = spec.val :: st2.stack := by
                      have hs := SameRuntimeData.stack_eq hStep
                      simpa [EvmYul.EVM.State.replaceStackAndIncrPC,
                        EvmYul.EVM.State.incrPC, EvmYul.Stack.push] using hs
                    have hSh1 : st1.toSharedState = st2.toSharedState := by
                      simpa [PendingPush, SameRuntimeData, Assembly.eraseRuntimeControl,
                        EvmYul.EVM.State.replaceStackAndIncrPC, EvmYul.EVM.State.incrPC] using
                        congrArg EvmYul.EVM.State.toSharedState hStep
                    cases hKind : spec.kind with
                    | cancel tailX =>
                        rw [hKind] at hKindSpec
                        have hPopType : Instr.type? .pop b.input = some spec.sMid := by
                          unfold Instr.type?
                          rw [hXSlots, hsMidEq]
                        have hTailType : Block.bodyType? tailX spec.sMid = some b.output := by
                          have hBT := hbTyped.1
                          rw [hKindSpec] at hBT
                          simpa [Block.bodyType?, hPopType] using hBT
                        have hTailPC : tailX.Forall Instr.ProgramCounterIndependent := by
                          unfold Block.ProgramCounterIndependent at hbPC
                          rw [hKindSpec] at hbPC
                          exact forall_pcIndependent_tail_of_cons hbPC
                        rcases st1 with ⟨sh1, pc1, stk1, ex1⟩
                        change stk1 = spec.val :: st2.stack at hStk1
                        change sh1 = st2.toSharedState at hSh1
                        subst stk1; subst sh1
                        let st1AfterPop : EVMState :=
                          (⟨st2.toSharedState, pc1, spec.val :: st2.stack, ex1⟩ : EVMState).replaceStackAndIncrPC
                            st2.stack 1
                        have hPopStep :
                            Assembly.PrimOp.pop.step ⟨st2.toSharedState, pc1, spec.val :: st2.stack, ex1⟩ =
                              .ok st1AfterPop := rfl
                        have hAfterPopSame : SameRuntimeData st1AfterPop st2 := by
                          cases st2
                          simp [st1AfterPop, SameRuntimeData, Assembly.eraseRuntimeControl,
                            EvmYul.EVM.State.replaceStackAndIncrPC, EvmYul.EVM.State.incrPC]
                        have hTailRel :=
                          InteractionCongruence.Block.openRunBody_runtimeRel
                            hTailType hTailPC hAfterPopSame
                        simp only [hKind]
                        unfold Control.Block.run
                        rw [show Control.Block.runBody Instr.openRunState = Block.openRunBody from rfl]
                        simp only [hKindSpec, Bind.bind]
                        rw [openRunBody_nonprim_cons (by intro op; simp)]
                        simp only [TypedCfg.Instr.runAt, hPopType, Option.elim_some,
                          Instr.runState, hPopStep]
                        refine Simulation.Interaction.Rel.bind_custom hTailRel ?_
                        intro _ _ hP
                        cases hP with
                        | error hErr => exact .done (Or.inr ⟨.error hErr, by simp⟩)
                        | ok hOk =>
                            rename_i lp rp
                            rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
                            rcases hOk with ⟨hS, hLS, hRS⟩
                            change SameRuntimeData la ra at hS
                            change ls = b.output at hLS; change rs = b.output at hRS
                            subst ls; subst rs
                            dsimp only
                            simp only [↓reduceIte]
                            exact finish_non_target_outcome hbMem hSrc hS
                    | forward =>
                        rw [hKind] at hKindSpec
                        rcases hKindSpec with ⟨hBMeta, hOutLen, hOutTail⟩
                        simp only [hKind]
                        unfold Control.Block.run
                        rw [show Control.Block.runBody Instr.openRunState = Block.openRunBody from rfl]
                        simp only [Bind.bind]
                        rw [openRunBody_all_zeroWidthMeta b.body b.input b.output st1 hBMeta hbTyped.1]
                        rw [openRunBody_push_cons spec.val (MetadataStrip.footerFor b.output) spec.sMid st2]
                        let st2Pushed := st2.replaceStackAndIncrPC (st2.stack.push spec.val)
                          (Assembly.pushPcDelta spec.val)
                        have hPushShapeLen :
                            ({ spec.sMid with slots := .literal spec.val :: spec.sMid.slots } : Shape).length =
                              b.output.length := by
                          simp [Shape.length] at hOutLen ⊢; omega
                        have hPushShapeTail :
                            ({ spec.sMid with slots := .literal spec.val :: spec.sMid.slots } : Shape).tail =
                              b.output.tail := hOutTail.symm
                        rw [MetadataStrip.openRunBody_footerFor _ b.output st2Pushed hPushShapeLen hPushShapeTail]
                        simp only [Simulation.Interaction.bind, ↓reduceIte]
                        have hSamePush : SameRuntimeData st1 st2Pushed := by
                          rcases st1 with ⟨sh1, pc1, stk1, ex1⟩
                          rcases st2 with ⟨sh2, pc2, stk2, ex2⟩
                          change stk1 = spec.val :: stk2 at hStk1
                          change sh1 = sh2 at hSh1
                          subst stk1; subst sh1
                          simp [st2Pushed, SameRuntimeData, Assembly.eraseRuntimeControl,
                            EvmYul.EVM.State.replaceStackAndIncrPC, EvmYul.EVM.State.incrPC,
                            EvmYul.Stack.push]
                        exact finish_non_target_outcome hbMem hSrc hSamePush
              · simp at hTgtUnf

/-! ## Checked Fail-Open Wrapper & `k`-Step Iteration -/

def hasAnyRawEdge (program : Program) : Bool :=
  program.blocks.any (fun a => (cleanSrc? program a).isSome)

def checkedSeamOnce (program : Program) : Program :=
  if hasAnyRawEdge program then
    let next := seamOnce program
    if next.wellTyped? && next.programCounterIndependent? then
      next
    else
      program
  else
    program

@[simp] theorem checkedSeamOnce_entry (program : Program) :
    (checkedSeamOnce program).entry = program.entry := by
  unfold checkedSeamOnce
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem checkedSeamOnce_wellTyped {program : Program}
    (h : program.WellTyped) :
    (checkedSeamOnce program).WellTyped := by
  unfold checkedSeamOnce
  by_cases hE : hasAnyRawEdge program = true
  · rw [if_pos hE]
    dsimp only
    by_cases hC : ((seamOnce program).wellTyped? && (seamOnce program).programCounterIndependent?) = true
    · rw [if_pos hC]
      exact Program.wellTyped_of_check ((Bool.and_eq_true _ _).mp hC).1
    · rw [if_neg hC]; exact h
  · rw [if_neg hE]; exact h

theorem checkedSeamOnce_programCounterIndependent {program : Program}
    (h : program.ProgramCounterIndependent) :
    (checkedSeamOnce program).ProgramCounterIndependent := by
  unfold checkedSeamOnce
  by_cases hE : hasAnyRawEdge program = true
  · rw [if_pos hE]
    dsimp only
    by_cases hC : ((seamOnce program).wellTyped? && (seamOnce program).programCounterIndependent?) = true
    · rw [if_pos hC]
      exact Program.programCounterIndependent_of_check ((Bool.and_eq_true _ _).mp hC).2
    · rw [if_neg hC]; exact h
  · rw [if_neg hE]; exact h

def CheckedSeamStepRel (program : Program) (label : Label) (st1 st2 : EVMState) : Prop :=
  if hasAnyRawEdge program = true ∧
      ((seamOnce program).wellTyped? && (seamOnce program).programCounterIndependent?) = true then
    SeamStepRel program label st1 st2
  else
    SameRuntimeData st1 st2

theorem checkedSeamStepRel_entry (program : Program) (st : EVMState) :
    CheckedSeamStepRel program program.entry st st := by
  unfold CheckedSeamStepRel
  split
  · exact seamStepRel_entry program st
  · exact SameRuntimeData.refl st

def CheckedSeamOutcomeRel (program : Program) :
    Except EVMException Outcome → Except EVMException Outcome → Prop :=
  fun o1 o2 =>
    (∃ next s1 s2,
      o1 = .ok (.jump next s1) ∧
      o2 = .ok (.jump next s2) ∧
      CheckedSeamStepRel program next s1 s2) ∨
    (InteractionCongruence.Block.RuntimeOutcomeRel o1 o2 ∧
      ∀ next s, o1 ≠ .ok (.jump next s))

theorem openStep_checkedSeamOnce_congr
    {program : Program} {label : Label}
    {st1 st2 : EVMState}
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hStep : CheckedSeamStepRel program label st1 st2) :
    Simulation.Interaction.Rel (CheckedSeamOutcomeRel program)
      (InteractionSemantics.Program.openStep program label st1)
      (InteractionSemantics.Program.openStep (checkedSeamOnce program) label st2) := by
  unfold CheckedSeamStepRel at hStep
  unfold checkedSeamOnce
  by_cases hE : hasAnyRawEdge program = true
  · rw [if_pos hE]
    dsimp only
    by_cases hC : ((seamOnce program).wellTyped? && (seamOnce program).programCounterIndependent?) = true
    · rw [if_pos hC]
      rw [if_pos ⟨hE, hC⟩] at hStep
      refine Simulation.Interaction.Rel.mono
        (openStep_seamOnce_congr hTyped hIndependent hStep) ?_
      intro o1 o2 hO
      rcases hO with ⟨next, s1, s2, h1, h2, hN⟩ | hTerm
      · refine Or.inl ⟨next, s1, s2, h1, h2, ?_⟩
        unfold CheckedSeamStepRel; rw [if_pos ⟨hE, hC⟩]; exact hN
      · exact Or.inr hTerm
    · rw [if_neg hC]
      have hNot : ¬(hasAnyRawEdge program = true ∧
          ((seamOnce program).wellTyped? && (seamOnce program).programCounterIndependent?) = true) :=
        fun h => hC h.2
      rw [if_neg hNot] at hStep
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
                      unfold CheckedSeamStepRel; rw [if_neg hNot]; exact hS12
          | fallthrough _ | returnDispatch _ | halt _ _ | invalid _ =>
              exact Or.inr ⟨hR, by simp⟩
  · rw [if_neg hE]
    have hNot : ¬(hasAnyRawEdge program = true ∧
        ((seamOnce program).wellTyped? && (seamOnce program).programCounterIndependent?) = true) :=
      fun h => hE h.1
    rw [if_neg hNot] at hStep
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
                    unfold CheckedSeamStepRel; rw [if_neg hNot]; exact hS12
        | fallthrough _ | returnDispatch _ | halt _ _ | invalid _ =>
            exact Or.inr ⟨hR, by simp⟩

def seamIter : Nat → Program → Program
  | 0, p => p
  | k + 1, p => seamIter k (checkedSeamOnce p)

@[simp] theorem seamIter_entry : ∀ (k : Nat) (p : Program), (seamIter k p).entry = p.entry
  | 0, _ => rfl
  | k + 1, p => by simp [seamIter, seamIter_entry k]

theorem seamIter_wellTyped :
    ∀ (k : Nat) {p : Program}, p.WellTyped → (seamIter k p).WellTyped
  | 0, _, h => h
  | k + 1, _, h => seamIter_wellTyped k (checkedSeamOnce_wellTyped h)

theorem seamIter_programCounterIndependent :
    ∀ (k : Nat) {p : Program},
      p.ProgramCounterIndependent → (seamIter k p).ProgramCounterIndependent
  | 0, _, h => h
  | k + 1, _, h => seamIter_programCounterIndependent k (checkedSeamOnce_programCounterIndependent h)

def SeamIterStepRel : Nat → Program → Label → EVMState → EVMState → Prop
  | 0, _, _, s1, s2 => SameRuntimeData s1 s2
  | k + 1, p, lbl, s1, s3 =>
      ∃ s2, CheckedSeamStepRel p lbl s1 s2 ∧
        SeamIterStepRel k (checkedSeamOnce p) lbl s2 s3

theorem seamIterStepRel_entry :
    ∀ (k : Nat) (p : Program) (st : EVMState),
      SeamIterStepRel k p p.entry st st
  | 0, _, st => SameRuntimeData.refl st
  | k + 1, p, st =>
      ⟨st, checkedSeamStepRel_entry p st,
        by simpa using seamIterStepRel_entry k (checkedSeamOnce p) st⟩

def SeamIterOutcomeRel (k : Nat) (p : Program) :
    Except EVMException Outcome → Except EVMException Outcome → Prop :=
  fun o1 o2 =>
    (∃ next s1 s2,
      o1 = .ok (.jump next s1) ∧
      o2 = .ok (.jump next s2) ∧
      SeamIterStepRel k p next s1 s2) ∨
    (InteractionCongruence.Block.RuntimeOutcomeRel o1 o2 ∧
      ∀ next s, o1 ≠ .ok (.jump next s))

theorem openStep_seamIter_congr :
    ∀ (k : Nat) {p : Program} {label : Label} {st1 st2 : EVMState},
      p.WellTyped →
      p.ProgramCounterIndependent →
      SeamIterStepRel k p label st1 st2 →
      Simulation.Interaction.Rel (SeamIterOutcomeRel k p)
        (InteractionSemantics.Program.openStep p label st1)
        (InteractionSemantics.Program.openStep (seamIter k p) label st2)
  | 0, p, label, st1, st2, hWT, hPC, hStep => by
      refine Simulation.Interaction.Rel.mono
        (InteractionCongruence.Program.openStep_runtimeRel hWT hPC hStep) ?_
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
                      exact Or.inl ⟨next, s1, s2, rfl, rfl, hS12⟩
          | fallthrough _ | returnDispatch _ | halt _ _ | invalid _ =>
              exact Or.inr ⟨hR, by simp⟩
  | k + 1, p, label, st1, st3, hWT, hPC, ⟨st2, h1, h2⟩ => by
      have hOne := openStep_checkedSeamOnce_congr hWT hPC h1
      have hRest := openStep_seamIter_congr k
        (checkedSeamOnce_wellTyped hWT)
        (checkedSeamOnce_programCounterIndependent hPC) h2
      simp only [seamIter]
      refine Simulation.Interaction.Rel.mono
        (Simulation.Interaction.Rel.trans hOne hRest) ?_
      rintro o1 o3 ⟨o2, hO12, hO23⟩
      rcases hO12 with ⟨next, s1, s2, ho1, ho2, hS12⟩ | ⟨hR12, hNotJ1⟩
      · rw [ho2] at hO23
        rcases hO23 with ⟨next', s2', s3, ho2', ho3, hS23⟩ | ⟨_, hNotJ2⟩
        · simp only [Except.ok.injEq, Outcome.jump.injEq] at ho2'
          rcases ho2' with ⟨rfl, rfl⟩
          exact Or.inl ⟨next, s1, s3, ho1, ho3, ⟨s2, hS12, hS23⟩⟩
        · exact False.elim (hNotJ2 next s2 rfl)
      · rcases hO23 with ⟨next', s2', s3, ho2', _, _⟩ | ⟨hR23, _⟩
        · exfalso
          rw [ho2'] at hR12
          cases hR12 with
          | ok hOut =>
              cases hOut with
              | jump _ _ => exact hNotJ1 next' _ rfl
        · exact Or.inr ⟨runtimeOutcomeRel_trans hR12 hR23, hNotJ1⟩

end SeamPushPop
end TypedCfg
end EvmCompiler

