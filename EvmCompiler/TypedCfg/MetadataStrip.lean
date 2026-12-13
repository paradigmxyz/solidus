import EvmCompiler.TypedCfg.PeepholeProgram
import EvmCompiler.TypedCfg.VirtualStackCanon

/-!
# Metadata stripping & `.unwind` expansion before virtual-stack scheduling

Replaces interior zero-width metadata instructions (`.bindLocals`, `.bindScratch`,
`.relabel`) with `[]` and expands `.unwind target` into explicit `.pop`
instructions, restoring `block.output` at the end of the body via
`[.bindLocals 0 (replicate output.length ""), .relabel output]`.

This unlocks two stacked wins:
1. `VirtualStackCanon` previously bailed out (`none`) on every block containing
   `.unwind`; after expansion, both single-block and two-block virtual-stack
   canonicalisation optimize `.unwind`-bearing scope-exit blocks.
2. Dead Yul zero-initialisations (`.push 0 :: .bindLocals 0 [x] :: .unwind/.pop`)
   become adjacent `.push 0 :: .pop` pairs and are eliminated by `postPeepholeProgram`.
-/

namespace EvmCompiler
namespace TypedCfg
namespace MetadataStrip

open Assembly (EVMState SameRuntimeData)
open InteractionSemantics
open InteractionCongruence
open Peephole

def stripBodyFrom : List Instr → Shape → List Instr
  | [], _ => []
  | instr :: rest, shape =>
      match instr.type? shape with
      | none => instr :: rest
      | some nextShape =>
          match instr with
          | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ =>
              stripBodyFrom rest nextShape
          | .unwind target =>
              List.replicate (shape.length - target.length) Instr.pop ++
                stripBodyFrom rest nextShape
          | _ =>
              instr :: stripBodyFrom rest nextShape

def footerFor (output : Shape) : List Instr :=
  [ .bindLocals 0 (List.replicate output.length Shape.anonymousBinder)
  , .relabel output
  ]

def stripBlockBody (block : Block) : List Instr :=
  stripBodyFrom block.body block.input ++ footerFor block.output

def stripBlock (block : Block) : Block :=
  if VirtualStack.hasRuntimeEvent block then
    { block with body := stripBlockBody block }
  else
    block

def stripMetadataProgram (program : Program) : Program :=
  { program with blocks := program.blocks.map stripBlock }

@[simp] theorem stripBlock_label (b : Block) : (stripBlock b).label = b.label := by
  unfold stripBlock; split <;> rfl
@[simp] theorem stripBlock_input (b : Block) : (stripBlock b).input = b.input := by
  unfold stripBlock; split <;> rfl
@[simp] theorem stripBlock_output (b : Block) : (stripBlock b).output = b.output := by
  unfold stripBlock; split <;> rfl
@[simp] theorem stripBlock_term (b : Block) : (stripBlock b).term = b.term := by
  unfold stripBlock; split <;> rfl

@[simp] theorem stripMetadataProgram_entry (p : Program) :
    (stripMetadataProgram p).entry = p.entry := rfl
@[simp] theorem stripMetadataProgram_blocks (p : Program) :
    (stripMetadataProgram p).blocks = p.blocks.map stripBlock := rfl

theorem findBlock?_stripMetadataProgram (program : Program) (label : Label) :
    (stripMetadataProgram program).findBlock? label =
      (program.findBlock? label).map stripBlock := by
  simp only [stripMetadataProgram, Program.findBlock?]
  induction program.blocks with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.find?_cons, stripBlock_label]
      by_cases h : (b.label == label) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, if_false]; exact ih

theorem hasRuntimeEvent_of_stripBlock {b : Block}
    (h : VirtualStack.hasRuntimeEvent (stripBlock b) = true) :
    VirtualStack.hasRuntimeEvent b = true := by
  unfold stripBlock at h
  by_cases hEv : VirtualStack.hasRuntimeEvent b = true
  · exact hEv
  · have hF : VirtualStack.hasRuntimeEvent b = false :=
      Bool.eq_false_of_not_eq_true hEv
    simp [hF] at h

/-! ## `ProgramCounterIndependent` preservation -/

theorem forall_pcIndependent_append {l1 l2 : List Instr}
    (h1 : l1.Forall Instr.ProgramCounterIndependent)
    (h2 : l2.Forall Instr.ProgramCounterIndependent) :
    (l1 ++ l2).Forall Instr.ProgramCounterIndependent := by
  rw [List.forall_iff_forall_mem] at h1 h2 ⊢
  intro x hx
  rcases List.mem_append.mp hx with hx1 | hx2
  · exact h1 x hx1
  · exact h2 x hx2

theorem forall_pcIndependent_replicate_pop (n : Nat) :
    (List.replicate n Instr.pop).Forall Instr.ProgramCounterIndependent := by
  rw [List.forall_iff_forall_mem]
  intro x hx
  rw [List.eq_of_mem_replicate hx]
  trivial

theorem stripBodyFrom_pcIndependent :
    ∀ (body : List Instr) (shape : Shape),
      body.Forall Instr.ProgramCounterIndependent →
      (stripBodyFrom body shape).Forall Instr.ProgramCounterIndependent
  | [], _, _ => by simp [stripBodyFrom]
  | instr :: rest, shape, hPC => by
      have hHead := pcIndependent_head_of_cons hPC
      have hTail := forall_pcIndependent_tail_of_cons hPC
      unfold stripBodyFrom
      cases hType : instr.type? shape with
      | none => exact hPC
      | some nextShape =>
          have ih := stripBodyFrom_pcIndependent rest nextShape hTail
          cases instr with
          | bindLocals _ _ | bindScratch _ _ _ | relabel _ => exact ih
          | unwind target =>
              exact forall_pcIndependent_append
                (forall_pcIndependent_replicate_pop _) ih
          | _ => exact (List.forall_cons _ _ _).mpr ⟨hHead, ih⟩

theorem stripMetadataProgram_programCounterIndependent {program : Program}
    (h : program.ProgramCounterIndependent) :
    (stripMetadataProgram program).ProgramCounterIndependent := by
  unfold Program.ProgramCounterIndependent at h ⊢
  rw [stripMetadataProgram_blocks, List.forall_iff_forall_mem]
  rw [List.forall_iff_forall_mem] at h
  intro b hb
  rw [List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  have hb0PC := h b0 hb0
  unfold stripBlock
  split
  · unfold Block.ProgramCounterIndependent stripBlockBody footerFor
    apply forall_pcIndependent_append
      (stripBodyFrom_pcIndependent b0.body b0.input hb0PC)
    rw [List.forall_iff_forall_mem]
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> trivial
  · exact hb0PC

/-! ## Shape / `WellTyped` preservation -/

theorem slotsAgree_replicate_word :
    ∀ (n : Nat) (ys : List Slot),
      Shape.slotsAgree (List.replicate n Slot.word) ys = true
  | 0, _ => by simp [Shape.slotsAgree]
  | n + 1, [] => by simp [List.replicate_succ, Shape.slotsAgree]
  | n + 1, y :: ys => by
      simp [List.replicate_succ, Shape.slotsAgree, slotsAgree_replicate_word n ys]

theorem footerFor_bodyType? (shape' output : Shape)
    (hLen : shape'.length = output.length)
    (hTail : shape'.tail = output.tail) :
    Block.bodyType? (footerFor output) shape' = some output := by
  have hSlotsLen : shape'.slots.length = output.length := hLen
  have hDrop : shape'.slots.drop output.length = [] := by
    rw [← hSlotsLen]; exact List.drop_length
  have hBind :
      Instr.type?
        (.bindLocals 0 (List.replicate output.length Shape.anonymousBinder))
        shape' =
        some { slots := List.replicate output.length Slot.word, tail := output.tail } := by
    unfold Instr.type? Shape.bindLocals?
    simp [hLen, hDrop, hTail, Shape.slotOfBinder_replicate]
  have hRelabel :
      Instr.type? (.relabel output)
        { slots := List.replicate output.length Slot.word, tail := output.tail } =
        some output := by
    unfold Instr.type? Shape.relabelCompatible
    simp [Shape.length, slotsAgree_replicate_word]
  simp [footerFor, Block.bodyType?, hBind, hRelabel]

theorem bodyType?_append :
    ∀ (l1 l2 : List Instr) (s0 : Shape),
      Block.bodyType? (l1 ++ l2) s0 =
        (Block.bodyType? l1 s0).bind (Block.bodyType? l2)
  | [], l2, s0 => by simp [Block.bodyType?]
  | i :: rest, l2, s0 => by
      simp only [List.cons_append, Block.bodyType?]
      cases i.type? s0 with
      | none => rfl
      | some s1 => exact bodyType?_append rest l2 s1

theorem bodyType?_replicate_pop :
    ∀ (k : Nat) (s : Shape),
      k ≤ s.length →
      Block.bodyType? (List.replicate k Instr.pop) s =
        some { s with slots := s.slots.drop k }
  | 0, s, _ => by cases s; simp [Block.bodyType?]
  | k + 1, s, hLe => by
      cases hs : s.slots with
      | nil =>
          unfold Shape.length at hLe
          rw [hs] at hLe
          simp at hLe
      | cons hd tl =>
          have hLe' : k ≤ ({ s with slots := tl } : Shape).length := by
            unfold Shape.length at hLe ⊢
            rw [hs] at hLe
            simpa using Nat.le_of_succ_le_succ hLe
          have ih := bodyType?_replicate_pop k { s with slots := tl } hLe'
          simp [List.replicate_succ, Block.bodyType?, Instr.type?, hs, ih]

theorem instr_type?_of_same_len_tail {instr : Instr} {s sNext s' : Shape}
    (hNonMeta :
      match instr with
      | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ | .unwind _ => False
      | _ => True)
    (hType : instr.type? s = some sNext)
    (hLen : s'.length = s.length)
    (hTail : s'.tail = s.tail) :
    ∃ sNext',
      instr.type? s' = some sNext' ∧
        sNext'.length = sNext.length ∧
        sNext'.tail = sNext.tail := by
  cases instr with
  | bindLocals _ _ | bindScratch _ _ _ | relabel _ | unwind _ =>
      exact False.elim hNonMeta
  | push v =>
      simp only [Instr.type?, Option.some.injEq] at hType
      subst hType
      refine ⟨{ s' with slots := .literal v :: s'.slots }, rfl, ?_, hTail⟩
      simp [Shape.length] at hLen ⊢; omega
  | returnToken v =>
      simp only [Instr.type?, Option.some.injEq] at hType
      subst hType
      refine ⟨{ s' with slots := .returnPC v.toNat :: s'.slots }, rfl, ?_, hTail⟩
      simp [Shape.length] at hLen ⊢; omega
  | prim op =>
      unfold Instr.type? at hType ⊢
      cases hAr : op.stackArity? with
      | none => simp [hAr] at hType
      | some ar =>
          rcases ar with ⟨inAr, outAr⟩
          simp only [hAr] at hType ⊢
          by_cases hB : inAr ≤ s.length
          · have hB' : inAr ≤ s'.length := by omega
            simp only [hB, if_true, Option.some.injEq] at hType
            subst hType
            simp only [hB', if_true]
            refine ⟨_, rfl, ?_, ?_⟩
            · simp [Shape.pushWords, Shape.pop, Shape.length] at hLen ⊢
              omega
            · simp [Shape.pushWords, Shape.pop, hTail]
          · simp [hB] at hType
  | pop =>
      cases hs : s.slots with
      | nil => simp [Instr.type?, hs] at hType
      | cons a as =>
          simp only [Instr.type?, hs, Option.some.injEq] at hType
          subst hType
          have hPos : 0 < s'.slots.length := by
            unfold Shape.length at hLen; rw [hs] at hLen; simp at hLen; omega
          cases hs' : s'.slots with
          | nil => rw [hs'] at hPos; simp at hPos
          | cons b bs =>
              refine ⟨{ s' with slots := bs }, by simp [Instr.type?, hs'], ?_, hTail⟩
              unfold Shape.length at hLen ⊢
              rw [hs, hs'] at hLen
              simpa using hLen
  | dup d =>
      obtain ⟨hd16, hdLen, hNextLen⟩ := Instr.length_of_type?_dup hType
      have hTailEq := Instr.tail_of_type? hType
      have hIdx : d < s'.slots.length := by
        unfold Shape.length at hdLen hLen; omega
      have hGet' : s'.get? d = some (s'.slots[d]'hIdx) := by
        simp [Shape.get?]
      refine ⟨{ s' with slots := (s'.slots[d]'hIdx) :: s'.slots }, ?_, ?_, ?_⟩
      · simp [Instr.type?, hd16, hGet']
      · rw [hNextLen, ← hLen]; simp [Shape.length]
      · rw [hTailEq]; exact hTail
  | swap d =>
      obtain ⟨hd16, hdLen, hNextLen⟩ := Instr.length_of_type?_swap hType
      have hTailEq := Instr.tail_of_type? hType
      have hPos : 0 < s'.slots.length := by
        unfold Shape.length at hdLen hLen; omega
      cases hs' : s'.slots with
      | nil => rw [hs'] at hPos; simp at hPos
      | cons top' rest' =>
          have hIdx : d + 1 < (top' :: rest').length := by
            unfold Shape.length at hdLen hLen; rw [hs'] at hLen; omega
          have hGet' : s'.get? (d + 1) = some ((top' :: rest')[d + 1]'hIdx) := by
            simp [Shape.get?, hs']
          refine ⟨{ s' with slots := ((top' :: rest')[d + 1]'hIdx) :: rest'.set d top' },
            ?_, ?_, ?_⟩
          · simp [Instr.type?, hd16, hs', hGet']
          · rw [hNextLen, ← hLen]; simp [Shape.length, hs']
          · rw [hTailEq]; exact hTail

theorem stripBodyFrom_bodyType? :
    ∀ (body : List Instr) (s s' output : Shape),
      Block.bodyType? body s = some output →
      s'.length = s.length →
      s'.tail = s.tail →
      ∃ out',
        Block.bodyType? (stripBodyFrom body s) s' = some out' ∧
          out'.length = output.length ∧
          out'.tail = output.tail
  | [], s, s', output, hType, hLen, hTail => by
      simp only [Block.bodyType?, Option.some.injEq] at hType
      subst hType
      exact ⟨s', rfl, hLen, hTail⟩
  | instr :: rest, s, s', output, hType, hLen, hTail => by
      cases hHead : instr.type? s with
      | none => simp [Block.bodyType?, hHead] at hType
      | some nextS =>
          have hRestType : Block.bodyType? rest nextS = some output := by
            simpa [Block.bodyType?, hHead] using hType
          have hNextTail := Instr.tail_of_type? hHead
          unfold stripBodyFrom
          simp only [hHead]
          cases instr with
          | bindLocals offset names =>
              have hNextLen : nextS.length = s.length := by
                change Shape.bindLocals? offset names s = some nextS at hHead
                unfold Shape.bindLocals? at hHead
                by_cases hB : offset + names.length ≤ s.length
                · simp only [hB, if_true, Option.some.injEq] at hHead
                  subst hHead
                  unfold Shape.length at hB ⊢
                  simp [List.length_take, List.length_drop]
                  omega
                · simp [hB] at hHead
              exact stripBodyFrom_bodyType? rest nextS s' output hRestType
                (hLen.trans hNextLen.symm) (hTail.trans hNextTail.symm)
          | bindScratch baseDepth name slot =>
              have hNextLen : nextS.length = s.length := by
                unfold Instr.type? Shape.bindScratch? at hHead
                cases hG : s.slots[baseDepth]? with
                | none => simp [hG] at hHead
                | some _ =>
                    simp only [hG, Option.some.injEq] at hHead
                    subst hHead
                    simp [Shape.length]
              exact stripBodyFrom_bodyType? rest nextS s' output hRestType
                (hLen.trans hNextLen.symm) (hTail.trans hNextTail.symm)
          | relabel target =>
              have hNextLen : nextS.length = s.length :=
                Instr.length_of_type?_relabel hHead
              exact stripBodyFrom_bodyType? rest nextS s' output hRestType
                (hLen.trans hNextLen.symm) (hTail.trans hNextTail.symm)
          | unwind target =>
              have hUnw :
                  target.tail = s.tail ∧
                    target.length ≤ s.length ∧
                    nextS = target := by
                change Shape.unwindTo target s = some nextS at hHead
                unfold Shape.unwindTo at hHead
                by_cases hCond :
                    target.tail = s.tail ∧
                      target.length ≤ s.length ∧
                      s.slots.drop (s.length - target.length) = target.slots
                · simp [hCond] at hHead
                  exact ⟨hCond.1, hCond.2.1, hHead.symm⟩
                · simp [hCond] at hHead
              rcases hUnw with ⟨hTgtTail, hTgtLe, rfl⟩
              rw [bodyType?_append]
              have hKLe : s.length - nextS.length ≤ s'.length := by omega
              rw [bodyType?_replicate_pop (s.length - nextS.length) s' hKLe]
              simp only [Option.bind_some]
              have hMidLen :
                  ({ s' with slots := s'.slots.drop (s.length - nextS.length) } : Shape).length =
                    nextS.length := by
                unfold Shape.length at hLen hTgtLe ⊢
                simp; omega
              exact stripBodyFrom_bodyType? rest nextS
                { s' with slots := s'.slots.drop (s.length - nextS.length) } output
                hRestType hMidLen (hTail.trans hTgtTail.symm)
          | push v =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .push v) trivial hHead hLen hTail
              simp only [Block.bodyType?, hHead']
              exact stripBodyFrom_bodyType? rest nextS sNext' output hRestType hLen' hTail'
          | returnToken v =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .returnToken v) trivial hHead hLen hTail
              simp only [Block.bodyType?, hHead']
              exact stripBodyFrom_bodyType? rest nextS sNext' output hRestType hLen' hTail'
          | prim op =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .prim op) trivial hHead hLen hTail
              simp only [Block.bodyType?, hHead']
              exact stripBodyFrom_bodyType? rest nextS sNext' output hRestType hLen' hTail'
          | pop =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .pop) trivial hHead hLen hTail
              simp only [Block.bodyType?, hHead']
              exact stripBodyFrom_bodyType? rest nextS sNext' output hRestType hLen' hTail'
          | dup d =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .dup d) trivial hHead hLen hTail
              simp only [Block.bodyType?, hHead']
              exact stripBodyFrom_bodyType? rest nextS sNext' output hRestType hLen' hTail'
          | swap d =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .swap d) trivial hHead hLen hTail
              simp only [Block.bodyType?, hHead']
              exact stripBodyFrom_bodyType? rest nextS sNext' output hRestType hLen' hTail'

theorem stripBlockBody_bodyType? (block : Block)
    (hBody : Block.bodyType? block.body block.input = some block.output) :
    Block.bodyType? (stripBlockBody block) block.input = some block.output := by
  unfold stripBlockBody
  rw [bodyType?_append]
  obtain ⟨out', hOut', hLen, hTail⟩ :=
    stripBodyFrom_bodyType? block.body block.input block.input block.output
      hBody rfl rfl
  rw [hOut', Option.bind_some]
  exact footerFor_bodyType? out' block.output hLen hTail

theorem labelShape?_stripMetadataProgram (program : Program) (label : Label) :
    (stripMetadataProgram program).labelShape? label =
      program.labelShape? label := by
  unfold Program.labelShape?
  rw [findBlock?_stripMetadataProgram]
  cases program.findBlock? label with
  | none => rfl
  | some b => simp [Option.map]

theorem terminator_type?_stripMetadataProgram (program : Program) (shape : Shape)
    (term : Terminator) :
    term.type? (stripMetadataProgram program) shape =
      term.type? program shape := by
  unfold Terminator.type?
  rw [show (stripMetadataProgram program).labelShape? = program.labelShape? from
    funext (labelShape?_stripMetadataProgram program)]

theorem emittedLabels_stripMetadataProgram (program : Program) :
    (stripMetadataProgram program).EmittedLabels = program.EmittedLabels := by
  unfold Program.EmittedLabels
  rw [stripMetadataProgram_blocks, List.flatMap_map]
  congr 1
  funext b
  simp only [Function.comp_apply, stripBlock_label, stripBlock_term]

theorem stripMetadataProgram_wellTyped {program : Program}
    (h : program.WellTyped) :
    (stripMetadataProgram program).WellTyped := by
  obtain ⟨hUnique, hBlocks, hEntry, hEmitted⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Program.LabelsUnique at hUnique ⊢
    rw [stripMetadataProgram_blocks, List.pairwise_map]
    refine hUnique.imp ?_
    intro a b hab
    simpa only [stripBlock_label] using hab
  · unfold Program.AllBlocksTyped
    rw [stripMetadataProgram_blocks, List.forall_iff_forall_mem]
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    have hb0T := (List.forall_iff_forall_mem.mp hBlocks) b0 hb0
    refine ⟨?_, ?_⟩
    · unfold stripBlock
      split
      · exact stripBlockBody_bodyType? b0 hb0T.1
      · exact hb0T.1
    · simp only [stripBlock_output, stripBlock_term]
      rw [terminator_type?_stripMetadataProgram]
      exact hb0T.2
  · rw [stripMetadataProgram_entry, findBlock?_stripMetadataProgram]
    cases hFind : program.findBlock? program.entry with
    | none => exact absurd hFind hEntry
    | some _ => simp
  · unfold Program.EmittedLabelsUnique
    rw [emittedLabels_stripMetadataProgram]
    exact hEmitted

/-! ## Open-Semantics Congruence -/

theorem openRunAt_same_len_tail {instr : Instr} {s sNext s' sNext' : Shape}
    {st1 st2 : EVMState}
    (hNonMeta :
      match instr with
      | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ | .unwind _ => False
      | _ => True)
    (hType1 : instr.type? s = some sNext)
    (hType2 : instr.type? s' = some sNext')
    (hPC : instr.ProgramCounterIndependent)
    (hRel : SameRuntimeData st1 st2) :
    Simulation.Interaction.Rel
      (Simulation.Interaction.ExceptRel (fun a b => a = b)
        (fun l r : EVMState × Shape =>
          SameRuntimeData l.1 r.1 ∧ l.2 = sNext ∧ r.2 = sNext'))
      (Instr.openRunAt instr s st1)
      (Instr.openRunAt instr s' st2) := by
  have hStateEq : Instr.openRunState instr s' st2 = Instr.openRunState instr s st2 := by
    cases instr with
    | bindLocals _ _ | bindScratch _ _ _ | relabel _ | unwind _ =>
        exact False.elim hNonMeta
    | _ => rfl
  have hState := InteractionCongruence.Instr.openRunState_runtimeRel hType1 hPC hRel
  unfold Instr.openRunAt Control.Instr.runAt
  rw [hType1, hType2, hStateEq]
  simp only [Option.elim_some]
  apply Simulation.Interaction.Rel.bind hState
  intro targetAfter sourceAfter hAfter
  exact .done (.ok ⟨hAfter, rfl, rfl⟩)

theorem openRunBody_replicate_pop_eq_runPops :
    ∀ (k : Nat) (s' : Shape) (tail : List Instr) (st : EVMState),
      k ≤ s'.length →
      Block.openRunBody (List.replicate k Instr.pop ++ tail) s' st =
        match Instr.runPops k st with
        | .error e => .done (.error e)
        | .ok st' =>
            Block.openRunBody tail { s' with slots := s'.slots.drop k } st'
  | 0, s', tail, st, _ => by
      have hs : { s' with slots := s'.slots.drop 0 } = s' := by cases s'; rfl
      simp [Instr.runPops, hs]
  | k + 1, s', tail, st, hLe => by
      cases hs' : s'.slots with
      | nil =>
          unfold Shape.length at hLe; rw [hs'] at hLe; simp at hLe
      | cons hd tl =>
          have hPopType : Instr.type? .pop s' = some { s' with slots := tl } := by
            simp [Instr.type?, hs']
          have hLe' : k ≤ ({ s' with slots := tl } : Shape).length := by
            unfold Shape.length at hLe ⊢; rw [hs'] at hLe
            simpa using Nat.le_of_succ_le_succ hLe
          simp only [List.replicate_succ, List.cons_append]
          rw [openRunBody_nonprim_cons (by intro op; simp)]
          simp only [TypedCfg.Instr.runAt, hPopType, Option.elim_some, Instr.runState,
            Instr.runPops]
          cases hStep : Assembly.PrimOp.pop.step st with
          | error e => rfl
          | ok st1 =>
              have ih := openRunBody_replicate_pop_eq_runPops k
                { s' with slots := tl } tail st1 hLe'
              simpa [hs', List.drop_succ_cons] using ih

theorem pop_step_sameRuntimeData {st1 st2 : EVMState}
    (hRel : SameRuntimeData st1 st2) :
    match Assembly.PrimOp.pop.step st1, Assembly.PrimOp.pop.step st2 with
    | .error e1, .error e2 => e1 = e2
    | .ok r1, .ok r2 => SameRuntimeData r1 r2
    | _, _ => False := by
  have hStk := SameRuntimeData.stack_eq hRel
  rcases st1 with ⟨sh1, pc1, stk1, ex1⟩
  rcases st2 with ⟨sh2, pc2, stk2, ex2⟩
  change stk1 = stk2 at hStk
  subst stk2
  have hSh : sh1 = sh2 := by
    simpa [SameRuntimeData, Assembly.eraseRuntimeControl] using
      congrArg EvmYul.EVM.State.toSharedState hRel
  subst sh2
  cases stk1 with
  | nil =>
      have h1 : Assembly.PrimOp.pop.step ⟨sh1, pc1, [], ex1⟩ = .error .StackUnderflow := rfl
      have h2 : Assembly.PrimOp.pop.step ⟨sh1, pc2, [], ex2⟩ = .error .StackUnderflow := rfl
      rw [h1, h2]
  | cons x xs =>
      have h1 : Assembly.PrimOp.pop.step ⟨sh1, pc1, x :: xs, ex1⟩ =
          .ok ((⟨sh1, pc1, x :: xs, ex1⟩ : EVMState).replaceStackAndIncrPC xs 1) := rfl
      have h2 : Assembly.PrimOp.pop.step ⟨sh1, pc2, x :: xs, ex2⟩ =
          .ok ((⟨sh1, pc2, x :: xs, ex2⟩ : EVMState).replaceStackAndIncrPC xs 1) := rfl
      rw [h1, h2]
      simp [SameRuntimeData, Assembly.eraseRuntimeControl,
        EvmYul.EVM.State.replaceStackAndIncrPC, EvmYul.EVM.State.incrPC]

theorem runPops_sameRuntimeData :
    ∀ (k : Nat) {st1 st2 : EVMState},
      SameRuntimeData st1 st2 →
      match Instr.runPops k st1, Instr.runPops k st2 with
      | .error e1, .error e2 => e1 = e2
      | .ok r1, .ok r2 => SameRuntimeData r1 r2
      | _, _ => False
  | 0, _, _, hRel => hRel
  | k + 1, st1, st2, hRel => by
      have hOne := pop_step_sameRuntimeData hRel
      simp only [Instr.runPops]
      cases h1 : Assembly.PrimOp.pop.step st1 with
      | error e1 =>
          cases h2 : Assembly.PrimOp.pop.step st2 with
          | error e2 =>
              rw [h1, h2] at hOne
              change e1 = e2 at hOne
              exact hOne
          | ok r2 => rw [h1, h2] at hOne; exact False.elim hOne
      | ok r1 =>
          cases h2 : Assembly.PrimOp.pop.step st2 with
          | error e2 => rw [h1, h2] at hOne; exact False.elim hOne
          | ok r2 =>
              rw [h1, h2] at hOne
              exact runPops_sameRuntimeData k hOne

theorem openRunBody_footerFor (shape' output : Shape) (st : EVMState)
    (hLen : shape'.length = output.length)
    (hTail : shape'.tail = output.tail) :
    Block.openRunBody (footerFor output) shape' st =
      .done (.ok (st, output)) := by
  have hSlotsLen : shape'.slots.length = output.length := hLen
  have hDrop : shape'.slots.drop output.length = [] := by
    rw [← hSlotsLen]; exact List.drop_length
  have hBind :
      Instr.type?
        (.bindLocals 0 (List.replicate output.length Shape.anonymousBinder))
        shape' =
        some { slots := List.replicate output.length Slot.word, tail := output.tail } := by
    unfold Instr.type? Shape.bindLocals?
    simp [hLen, hDrop, hTail, Shape.slotOfBinder_replicate]
  have hRelabel :
      Instr.type? (.relabel output)
        { slots := List.replicate output.length Slot.word, tail := output.tail } =
        some output := by
    unfold Instr.type? Shape.relabelCompatible
    simp [Shape.length, slotsAgree_replicate_word]
  unfold footerFor
  rw [openRunBody_nonprim_cons (by intro op; simp)]
  simp only [TypedCfg.Instr.runAt, hBind, Option.elim_some, Instr.runState]
  change Block.openRunBody [Instr.relabel output]
    { slots := List.replicate output.length Slot.word, tail := output.tail } st = _
  rw [openRunBody_nonprim_cons (by intro op; simp)]
  simp only [TypedCfg.Instr.runAt, hRelabel, Option.elim_some, Instr.runState]
  rfl

theorem openRunBody_stripBodyFrom_congr :
    ∀ (body : List Instr) (s s' output : Shape) (st1 st2 : EVMState),
      Block.bodyType? body s = some output →
      body.Forall Instr.ProgramCounterIndependent →
      s'.length = s.length →
      s'.tail = s.tail →
      SameRuntimeData st1 st2 →
      Simulation.Interaction.Rel (Instr.RuntimeAtRel output)
        (Block.openRunBody body s st1)
        (Block.openRunBody (stripBodyFrom body s ++ footerFor output) s' st2)
  | [], s, s', output, st1, st2, hType, _hPC, hLen, hTail, hRel => by
      simp only [Block.bodyType?, Option.some.injEq] at hType
      subst hType
      simp only [stripBodyFrom, List.nil_append]
      rw [openRunBody_footerFor s' s st2 hLen hTail]
      exact .done (.ok ⟨hRel, rfl, rfl⟩)
  | instr :: rest, s, s', output, st1, st2, hType, hPC, hLen, hTail, hRel => by
      cases hHead : instr.type? s with
      | none => simp [Block.bodyType?, hHead] at hType
      | some nextS =>
          have hRestType : Block.bodyType? rest nextS = some output := by
            simpa [Block.bodyType?, hHead] using hType
          have hHeadPC := pcIndependent_head_of_cons hPC
          have hTailPC := forall_pcIndependent_tail_of_cons hPC
          have hNextTail := Instr.tail_of_type? hHead
          unfold stripBodyFrom
          simp only [hHead]
          cases instr with
          | bindLocals offset names =>
              have hNextLen : nextS.length = s.length := by
                change Shape.bindLocals? offset names s = some nextS at hHead
                unfold Shape.bindLocals? at hHead
                by_cases hB : offset + names.length ≤ s.length
                · simp only [hB, if_true, Option.some.injEq] at hHead
                  subst hHead
                  unfold Shape.length at hB ⊢
                  simp [List.length_take, List.length_drop]
                  omega
                · simp [hB] at hHead
              rw [openRunBody_nonprim_cons (by intro op; simp)]
              simp only [TypedCfg.Instr.runAt, hHead, Option.elim_some, Instr.runState]
              exact openRunBody_stripBodyFrom_congr rest nextS s' output st1 st2
                hRestType hTailPC (hLen.trans hNextLen.symm) (hTail.trans hNextTail.symm) hRel
          | bindScratch baseDepth name slot =>
              have hNextLen : nextS.length = s.length := by
                change Shape.bindScratch? baseDepth s = some nextS at hHead
                unfold Shape.bindScratch? at hHead
                cases hG : s.slots[baseDepth]? with
                | none => simp [hG] at hHead
                | some _ =>
                    simp only [hG, Option.some.injEq] at hHead
                    subst hHead; simp [Shape.length]
              rw [openRunBody_nonprim_cons (by intro op; simp)]
              simp only [TypedCfg.Instr.runAt, hHead, Option.elim_some, Instr.runState]
              exact openRunBody_stripBodyFrom_congr rest nextS s' output st1 st2
                hRestType hTailPC (hLen.trans hNextLen.symm) (hTail.trans hNextTail.symm) hRel
          | relabel target =>
              have hNextLen : nextS.length = s.length :=
                Instr.length_of_type?_relabel hHead
              rw [openRunBody_nonprim_cons (by intro op; simp)]
              simp only [TypedCfg.Instr.runAt, hHead, Option.elim_some, Instr.runState]
              exact openRunBody_stripBodyFrom_congr rest nextS s' output st1 st2
                hRestType hTailPC (hLen.trans hNextLen.symm) (hTail.trans hNextTail.symm) hRel
          | unwind target =>
              have hUnw :
                  target.tail = s.tail ∧
                    target.length ≤ s.length ∧
                    nextS = target := by
                change Shape.unwindTo target s = some nextS at hHead
                unfold Shape.unwindTo at hHead
                by_cases hCond :
                    target.tail = s.tail ∧
                      target.length ≤ s.length ∧
                      s.slots.drop (s.length - target.length) = target.slots
                · simp [hCond] at hHead
                  exact ⟨hCond.1, hCond.2.1, hHead.symm⟩
                · simp [hCond] at hHead
              rcases hUnw with ⟨hTgtTail, hTgtLe, rfl⟩
              rw [List.append_assoc]
              have hKLe : s.length - nextS.length ≤ s'.length := by omega
              rw [openRunBody_replicate_pop_eq_runPops (s.length - nextS.length) s' _ st2 hKLe]
              rw [openRunBody_nonprim_cons (by intro op; simp)]
              simp only [TypedCfg.Instr.runAt, hHead, Option.elim_some, Instr.runState]
              have hPopsRel := runPops_sameRuntimeData (s.length - nextS.length) hRel
              cases hP1 : Instr.runPops (s.length - nextS.length) st1 <;>
                cases hP2 : Instr.runPops (s.length - nextS.length) st2 <;>
                simp [hP1, hP2] at hPopsRel ⊢
              · exact .done (.error hPopsRel)
              · have hMidLen :
                    ({ s' with slots := s'.slots.drop (s.length - nextS.length) } : Shape).length =
                      nextS.length := by
                  unfold Shape.length at hLen hTgtLe ⊢; simp; omega
                exact openRunBody_stripBodyFrom_congr rest nextS
                  { s' with slots := s'.slots.drop (s.length - nextS.length) } output
                  _ _ hRestType hTailPC hMidLen (hTail.trans hTgtTail.symm) hPopsRel
          | push v =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .push v) trivial hHead hLen hTail
              have hStep := openRunAt_same_len_tail (instr := .push v) trivial hHead hHead' hHeadPC hRel
              simp only [List.cons_append]
              unfold Block.openRunBody Control.Block.runBody
              apply Simulation.Interaction.Rel.bind hStep
              intro lp rp hP
              rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
              rcases hP with ⟨hS, hLS, hRS⟩
              change SameRuntimeData la ra at hS
              change ls = nextS at hLS; change rs = sNext' at hRS
              subst ls; subst rs
              exact openRunBody_stripBodyFrom_congr rest nextS sNext' output la ra
                hRestType hTailPC hLen' hTail' hS
          | returnToken v =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .returnToken v) trivial hHead hLen hTail
              have hStep := openRunAt_same_len_tail (instr := .returnToken v) trivial hHead hHead' hHeadPC hRel
              simp only [List.cons_append]
              unfold Block.openRunBody Control.Block.runBody
              apply Simulation.Interaction.Rel.bind hStep
              intro lp rp hP
              rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
              rcases hP with ⟨hS, hLS, hRS⟩
              change SameRuntimeData la ra at hS
              change ls = nextS at hLS; change rs = sNext' at hRS
              subst ls; subst rs
              exact openRunBody_stripBodyFrom_congr rest nextS sNext' output la ra
                hRestType hTailPC hLen' hTail' hS
          | prim op =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .prim op) trivial hHead hLen hTail
              have hStep := openRunAt_same_len_tail (instr := .prim op) trivial hHead hHead' hHeadPC hRel
              simp only [List.cons_append]
              unfold Block.openRunBody Control.Block.runBody
              apply Simulation.Interaction.Rel.bind hStep
              intro lp rp hP
              rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
              rcases hP with ⟨hS, hLS, hRS⟩
              change SameRuntimeData la ra at hS
              change ls = nextS at hLS; change rs = sNext' at hRS
              subst ls; subst rs
              exact openRunBody_stripBodyFrom_congr rest nextS sNext' output la ra
                hRestType hTailPC hLen' hTail' hS
          | pop =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .pop) trivial hHead hLen hTail
              have hStep := openRunAt_same_len_tail (instr := .pop) trivial hHead hHead' hHeadPC hRel
              simp only [List.cons_append]
              unfold Block.openRunBody Control.Block.runBody
              apply Simulation.Interaction.Rel.bind hStep
              intro lp rp hP
              rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
              rcases hP with ⟨hS, hLS, hRS⟩
              change SameRuntimeData la ra at hS
              change ls = nextS at hLS; change rs = sNext' at hRS
              subst ls; subst rs
              exact openRunBody_stripBodyFrom_congr rest nextS sNext' output la ra
                hRestType hTailPC hLen' hTail' hS
          | dup d =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .dup d) trivial hHead hLen hTail
              have hStep := openRunAt_same_len_tail (instr := .dup d) trivial hHead hHead' hHeadPC hRel
              simp only [List.cons_append]
              unfold Block.openRunBody Control.Block.runBody
              apply Simulation.Interaction.Rel.bind hStep
              intro lp rp hP
              rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
              rcases hP with ⟨hS, hLS, hRS⟩
              change SameRuntimeData la ra at hS
              change ls = nextS at hLS; change rs = sNext' at hRS
              subst ls; subst rs
              exact openRunBody_stripBodyFrom_congr rest nextS sNext' output la ra
                hRestType hTailPC hLen' hTail' hS
          | swap d =>
              obtain ⟨sNext', hHead', hLen', hTail'⟩ :=
                instr_type?_of_same_len_tail (instr := .swap d) trivial hHead hLen hTail
              have hStep := openRunAt_same_len_tail (instr := .swap d) trivial hHead hHead' hHeadPC hRel
              simp only [List.cons_append]
              unfold Block.openRunBody Control.Block.runBody
              apply Simulation.Interaction.Rel.bind hStep
              intro lp rp hP
              rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
              rcases hP with ⟨hS, hLS, hRS⟩
              change SameRuntimeData la ra at hS
              change ls = nextS at hLS; change rs = sNext' at hRS
              subst ls; subst rs
              exact openRunBody_stripBodyFrom_congr rest nextS sNext' output la ra
                hRestType hTailPC hLen' hTail' hS

theorem openRun_stripBlock_congr
    (block : Block) {program : Program}
    (hBlockTyped : block.WellTyped program)
    (hBlockIndep : block.ProgramCounterIndependent)
    {state1 state2 : EVMState}
    (hRel : SameRuntimeData state1 state2) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Block.openRun block state1)
      (InteractionSemantics.Block.openRun (stripBlock block) state2) := by
  unfold stripBlock
  split
  · have hBody := openRunBody_stripBodyFrom_congr block.body block.input block.input
      block.output state1 state2 hBlockTyped.1 hBlockIndep rfl rfl hRel
    unfold InteractionSemantics.Block.openRun Control.Block.run stripBlockBody
    apply Simulation.Interaction.Rel.bind hBody
    intro lp rp hP
    rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
    rcases hP with ⟨hS, hSL, hSR⟩
    change SameRuntimeData la ra at hS
    change ls = block.output at hSL
    change rs = block.output at hSR
    subst ls; subst rs
    simp only [↓reduceIte]
    have hTerm := InteractionCongruence.Block.runTermChecked_runtimeRel
      (shape := block.output) (term := block.term) hS
    cases hLeft : TypedCfg.Block.runTermChecked block.output block.term la <;>
      cases hRight : TypedCfg.Block.runTermChecked block.output block.term ra <;>
      simp [hLeft, hRight] at hTerm ⊢
    all_goals exact .done hTerm
  · exact InteractionCongruence.Block.openRun_runtimeRel hBlockTyped hBlockIndep hRel

theorem openStep_stripMetadataProgram_congr
    {program : Program} {label : Label}
    {state1 state2 : EVMState}
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hRel : SameRuntimeData state1 state2) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Program.openStep program label state1)
      (InteractionSemantics.Program.openStep (stripMetadataProgram program) label state2) := by
  unfold InteractionSemantics.Program.openStep Control.Program.step
  rw [findBlock?_stripMetadataProgram]
  cases hFind : program.findBlock? label with
  | none =>
      simp only [hFind, Option.map_none]
      exact .done (.ok (Outcome.RuntimeRel.invalid hRel))
  | some block =>
      simp only [hFind, Option.map_some]
      have hMem : block ∈ program.blocks := List.mem_of_find?_eq_some hFind
      have hBlockTyped : block.WellTyped program :=
        (List.forall_iff_forall_mem.mp hTyped.2.1) block hMem
      have hBlockIndep : block.ProgramCounterIndependent :=
        (List.forall_iff_forall_mem.mp hIndependent) block hMem
      exact openRun_stripBlock_congr block hBlockTyped hBlockIndep hRel

def stripBlockMode (useOpt : Bool) (block : Block) : Block :=
  if useOpt then stripBlock block else block

def stripMetadataProgramMode (useOpt : Bool) (program : Program) : Program :=
  if useOpt then stripMetadataProgram program else program

@[simp] theorem stripBlockMode_input (useOpt : Bool) (b : Block) :
    (stripBlockMode useOpt b).input = b.input := by
  cases useOpt <;> simp [stripBlockMode]

@[simp] theorem stripMetadataProgramMode_entry (useOpt : Bool) (p : Program) :
    (stripMetadataProgramMode useOpt p).entry = p.entry := by
  cases useOpt <;> simp [stripMetadataProgramMode]

theorem findBlock?_stripMetadataProgramMode (useOpt : Bool) (program : Program) (label : Label) :
    (stripMetadataProgramMode useOpt program).findBlock? label =
      (program.findBlock? label).map (stripBlockMode useOpt) := by
  cases useOpt with
  | true => simpa [stripMetadataProgramMode, stripBlockMode] using findBlock?_stripMetadataProgram program label
  | false => cases h : program.findBlock? label <;> simp [stripMetadataProgramMode, stripBlockMode, h]

theorem hasRuntimeEvent_of_stripBlockMode {useOpt : Bool} {b : Block}
    (h : VirtualStack.hasRuntimeEvent (stripBlockMode useOpt b) = true) :
    VirtualStack.hasRuntimeEvent b = true := by
  cases useOpt with
  | true => exact hasRuntimeEvent_of_stripBlock (by simpa [stripBlockMode] using h)
  | false => simpa [stripBlockMode] using h

theorem stripMetadataProgramMode_wellTyped {useOpt : Bool} {program : Program}
    (h : program.WellTyped) :
    (stripMetadataProgramMode useOpt program).WellTyped := by
  cases useOpt with
  | true => exact stripMetadataProgram_wellTyped h
  | false => exact h

theorem stripMetadataProgramMode_programCounterIndependent {useOpt : Bool} {program : Program}
    (h : program.ProgramCounterIndependent) :
    (stripMetadataProgramMode useOpt program).ProgramCounterIndependent := by
  cases useOpt with
  | true => exact stripMetadataProgram_programCounterIndependent h
  | false => exact h

theorem openStep_stripMetadataProgramMode_congr
    {useOpt : Bool} {program : Program} {label : Label}
    {state1 state2 : EVMState}
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hRel : SameRuntimeData state1 state2) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Program.openStep program label state1)
      (InteractionSemantics.Program.openStep (stripMetadataProgramMode useOpt program) label state2) := by
  cases useOpt with
  | true => exact openStep_stripMetadataProgram_congr hTyped hIndependent hRel
  | false => exact InteractionCongruence.Program.openStep_runtimeRel hTyped hIndependent hRel

/-! ## Unconditional post-virtual metadata stripping (`stripAllBlocksProgram`) -/

def stripBlockUncond (block : Block) : Block :=
  { block with body := stripBlockBody block }

def stripAllBlocksProgram (program : Program) : Program :=
  { program with blocks := program.blocks.map stripBlockUncond }

@[simp] theorem stripBlockUncond_label (b : Block) : (stripBlockUncond b).label = b.label := rfl
@[simp] theorem stripBlockUncond_input (b : Block) : (stripBlockUncond b).input = b.input := rfl
@[simp] theorem stripBlockUncond_output (b : Block) : (stripBlockUncond b).output = b.output := rfl
@[simp] theorem stripBlockUncond_term (b : Block) : (stripBlockUncond b).term = b.term := rfl

@[simp] theorem stripAllBlocksProgram_entry (p : Program) :
    (stripAllBlocksProgram p).entry = p.entry := rfl
@[simp] theorem stripAllBlocksProgram_blocks (p : Program) :
    (stripAllBlocksProgram p).blocks = p.blocks.map stripBlockUncond := rfl

theorem findBlock?_stripAllBlocksProgram (program : Program) (label : Label) :
    (stripAllBlocksProgram program).findBlock? label =
      (program.findBlock? label).map stripBlockUncond := by
  simp only [stripAllBlocksProgram, Program.findBlock?]
  induction program.blocks with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.find?_cons, stripBlockUncond_label]
      by_cases h : (b.label == label) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, if_false]; exact ih

theorem stripAllBlocksProgram_programCounterIndependent {program : Program}
    (h : program.ProgramCounterIndependent) :
    (stripAllBlocksProgram program).ProgramCounterIndependent := by
  unfold Program.ProgramCounterIndependent at h ⊢
  rw [stripAllBlocksProgram_blocks, List.forall_iff_forall_mem]
  rw [List.forall_iff_forall_mem] at h
  intro b hb
  rw [List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  unfold stripBlockUncond Block.ProgramCounterIndependent stripBlockBody footerFor
  apply forall_pcIndependent_append
    (stripBodyFrom_pcIndependent b0.body b0.input (h b0 hb0))
  rw [List.forall_iff_forall_mem]
  intro x hx; simp at hx; rcases hx with rfl | rfl <;> trivial

theorem labelShape?_stripAllBlocksProgram (program : Program) (label : Label) :
    (stripAllBlocksProgram program).labelShape? label =
      program.labelShape? label := by
  unfold Program.labelShape?
  rw [findBlock?_stripAllBlocksProgram]
  cases program.findBlock? label <;> rfl

theorem stripAllBlocksProgram_wellTyped {program : Program}
    (h : program.WellTyped) :
    (stripAllBlocksProgram program).WellTyped := by
  obtain ⟨hUnique, hBlocks, hEntry, hEmitted⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Program.LabelsUnique at hUnique ⊢
    rw [stripAllBlocksProgram_blocks, List.pairwise_map]
    exact hUnique.imp (fun hab => hab)
  · unfold Program.AllBlocksTyped
    rw [stripAllBlocksProgram_blocks, List.forall_iff_forall_mem]
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    have hb0T := (List.forall_iff_forall_mem.mp hBlocks) b0 hb0
    refine ⟨stripBlockBody_bodyType? b0 hb0T.1, ?_⟩
    simp only [stripBlockUncond_output, stripBlockUncond_term]
    unfold Terminator.type?
    rw [show (stripAllBlocksProgram program).labelShape? = program.labelShape? from
      funext (labelShape?_stripAllBlocksProgram program)]
    exact hb0T.2
  · rw [stripAllBlocksProgram_entry, findBlock?_stripAllBlocksProgram]
    cases hFind : program.findBlock? program.entry with
    | none => exact absurd hFind hEntry
    | some _ => simp
  · unfold Program.EmittedLabelsUnique Program.EmittedLabels at hEmitted ⊢
    rw [stripAllBlocksProgram_blocks, List.flatMap_map]
    exact hEmitted

theorem openStep_stripAllBlocksProgram_congr
    {program : Program} {label : Label}
    {state1 state2 : EVMState}
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hRel : SameRuntimeData state1 state2) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Program.openStep program label state1)
      (InteractionSemantics.Program.openStep (stripAllBlocksProgram program) label state2) := by
  unfold InteractionSemantics.Program.openStep Control.Program.step
  rw [findBlock?_stripAllBlocksProgram]
  cases hFind : program.findBlock? label with
  | none =>
      simp only [hFind, Option.map_none]
      exact .done (.ok (Outcome.RuntimeRel.invalid hRel))
  | some block =>
      simp only [hFind, Option.map_some]
      have hMem : block ∈ program.blocks := List.mem_of_find?_eq_some hFind
      have hBlockTyped : block.WellTyped program :=
        (List.forall_iff_forall_mem.mp hTyped.2.1) block hMem
      have hBlockIndep : block.ProgramCounterIndependent :=
        (List.forall_iff_forall_mem.mp hIndependent) block hMem
      have hBody := openRunBody_stripBodyFrom_congr block.body block.input block.input
        block.output state1 state2 hBlockTyped.1 hBlockIndep rfl rfl hRel
      unfold stripBlockUncond Control.Block.run stripBlockBody
      rw [show Control.Block.runBody Instr.openRunState = Block.openRunBody from rfl]
      apply Simulation.Interaction.Rel.bind hBody
      intro lp rp hP
      rcases lp with ⟨la, ls⟩; rcases rp with ⟨ra, rs⟩
      rcases hP with ⟨hS, hSL, hSR⟩
      change SameRuntimeData la ra at hS
      change ls = block.output at hSL
      change rs = block.output at hSR
      subst ls; subst rs
      simp only [↓reduceIte]
      have hTerm := InteractionCongruence.Block.runTermChecked_runtimeRel
        (shape := block.output) (term := block.term) hS
      cases hLeft : TypedCfg.Block.runTermChecked block.output block.term la <;>
        cases hRight : TypedCfg.Block.runTermChecked block.output block.term ra <;>
        simp [hLeft, hRight] at hTerm ⊢
      all_goals exact .done hTerm

end MetadataStrip
end TypedCfg
end EvmCompiler
