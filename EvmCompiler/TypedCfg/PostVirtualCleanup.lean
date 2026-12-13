import EvmCompiler.TypedCfg.PeepholeProgram
import EvmCompiler.TypedCfg.VirtualStackPairPreservation
import EvmCompiler.TypedCfg.MetadataStrip
import EvmCompiler.TypedCfg.SeamPushPop
import EvmCompiler.TypedCfg.ReturnDispatchOpt

/-!
# Post-virtual-stack cleanup & standalone single-block virtual scheduling

1. `canonSinglesProgram`: runs certified virtual-stack canonicalisation on every
   standalone block (`hasRuntimeEvent block = true`) preserving `block.input` and
   `block.output`.
2. `postPeepholeProgram`: guard-free post-pass over every block body:
   - `commutePushesBody`: `.push a :: .push b :: .swap 0 → .push b :: .push a`
     (cascades with `push;pop` to collapse `.push a :: .push b :: .swap 0 :: .pop → .push b`)
   - `cancelPostBody`:
     - `.push _ :: .pop → ε` (value-invariant across immutable/library placeholders)
-/

namespace EvmCompiler
namespace TypedCfg
namespace PostVirtualCleanup

open Assembly (EVMState SameRuntimeData)
open InteractionSemantics
open InteractionCongruence
open Peephole

/-! ## 1. Guard-free `commutePushesBody` -/

def commutePushesBody : List Instr → List Instr
  | [] => []
  | instr :: rest =>
      match instr, commutePushesBody rest with
      | .push a, .push b :: .swap 0 :: rest' =>
          .push b :: .push a :: rest'
      | instr', tail => instr' :: tail

@[simp] theorem commutePushesBody_nil : commutePushesBody [] = [] := rfl

theorem commutePushesBody_cons (instr : Instr) (rest : List Instr) :
    commutePushesBody (instr :: rest) =
      match instr, commutePushesBody rest with
      | .push a, .push b :: .swap 0 :: rest' =>
          .push b :: .push a :: rest'
      | instr', tail => instr' :: tail := rfl

theorem forall_pcIndependent_cons {i : Instr} {rest : List Instr}
    (h1 : i.ProgramCounterIndependent)
    (h2 : rest.Forall Instr.ProgramCounterIndependent) :
    (i :: rest).Forall Instr.ProgramCounterIndependent :=
  (List.forall_cons _ i rest).mpr ⟨h1, h2⟩

theorem commutePushesBody_pcIndependent {body : List Instr}
    (hPC : body.Forall Instr.ProgramCounterIndependent) :
    (commutePushesBody body).Forall Instr.ProgramCounterIndependent := by
  induction body with
  | nil => simp
  | cons instr rest ih =>
      have hHead := pcIndependent_head_of_cons hPC
      have hTail := ih (forall_pcIndependent_tail_of_cons hPC)
      rw [commutePushesBody_cons]
      split
      · rename_i a b rest' hEq
        rw [hEq] at hTail
        have hRest' := forall_pcIndependent_tail_of_cons
          (forall_pcIndependent_tail_of_cons hTail)
        exact forall_pcIndependent_cons (by trivial)
          (forall_pcIndependent_cons (by trivial) hRest')
      · exact forall_pcIndependent_cons hHead hTail

theorem commutePushesBody_bodyType? :
    ∀ (body : List Instr) (input output : Shape),
      Block.bodyType? body input = some output →
      Block.bodyType? (commutePushesBody body) input = some output
  | [], _, _, h => by simpa using h
  | instr :: rest, input, output, h => by
      cases hHead : instr.type? input with
      | none => simp [Block.bodyType?, hHead] at h
      | some middle =>
          have hTail : Block.bodyType? rest middle = some output := by
            simpa [Block.bodyType?, hHead] using h
          have ih := commutePushesBody_bodyType? rest middle output hTail
          rw [commutePushesBody_cons]
          split
          · rename_i a b rest' hEq
            have hMid : middle = { input with slots := .literal a :: input.slots } := by
              simpa [Instr.type?] using hHead.symm
            subst hMid
            rw [hEq] at ih
            simpa [Block.bodyType?, Instr.type?, Shape.get?] using ih
          · simpa [Block.bodyType?, hHead] using ih

theorem openRunBody_commutePushes_congr :
    ∀ (body : List Instr) (input output : Shape) (state1 state2 : EVMState),
      Block.bodyType? body input = some output →
      body.Forall Instr.ProgramCounterIndependent →
      SameRuntimeData state1 state2 →
      Simulation.Interaction.Rel (Instr.RuntimeAtRel output)
        (Block.openRunBody (commutePushesBody body) input state1)
        (Block.openRunBody body input state2)
  | [], input, output, state1, state2, hType, _hPC, hRel => by
      have hOut : input = output := by simpa [Block.bodyType?] using hType
      subst hOut
      exact .done (.ok ⟨hRel, rfl, rfl⟩)
  | instr :: rest, input, output, state1, state2, hType, hPC, hRel => by
      cases hHeadType : instr.type? input with
      | none => simp [Block.bodyType?, hHeadType] at hType
      | some middle =>
          have hTailType : Block.bodyType? rest middle = some output := by
            simpa [Block.bodyType?, hHeadType] using hType
          have hHeadPC := pcIndependent_head_of_cons hPC
          have hTailPC := forall_pcIndependent_tail_of_cons hPC
          rw [commutePushesBody_cons]
          split
          · rename_i a b rest' hEq
            have hMid : middle = { input with slots := .literal a :: input.slots } := by
              simpa [Instr.type?] using hHeadType.symm
            subst hMid
            have hPushRel :
                SameRuntimeData
                  (state1.replaceStackAndIncrPC (state1.stack.push a) (Assembly.pushPcDelta a))
                  (state2.replaceStackAndIncrPC (state2.stack.push a) (Assembly.pushPcDelta a)) :=
              SameRuntimeData.replaceStackAndIncrPC (pcΔ := Assembly.pushPcDelta a) hRel
                (congrArg (fun st => st.push a) (SameRuntimeData.stack_eq hRel))
            have ihRest := openRunBody_commutePushes_congr rest
              { input with slots := .literal a :: input.slots } output
              (state1.replaceStackAndIncrPC (state1.stack.push a) (Assembly.pushPcDelta a))
              (state2.replaceStackAndIncrPC (state2.stack.push a) (Assembly.pushPcDelta a))
              hTailType hTailPC hPushRel
            rw [hEq] at ihRest
            have hRHS :
                Block.openRunBody (.push a :: rest) input state2 =
                  Block.openRunBody rest
                    { input with slots := .literal a :: input.slots }
                    (state2.replaceStackAndIncrPC (state2.stack.push a) (Assembly.pushPcDelta a)) :=
              openRunBody_push_cons a rest input state2
            let s1a := state1.replaceStackAndIncrPC (state1.stack.push a) (Assembly.pushPcDelta a)
            let s1ab := s1a.replaceStackAndIncrPC (s1a.stack.push b) (Assembly.pushPcDelta b)
            have hs1abStack : s1ab.stack = b :: a :: state1.stack := by
              simp [s1ab, s1a, EvmYul.EVM.State.replaceStackAndIncrPC,
                EvmYul.EVM.State.incrPC, EvmYul.Stack.push]
            have hSwap1 :
                Assembly.PrimOp.swap1.step s1ab =
                  .ok (s1ab.replaceStackAndIncrPC (a :: b :: state1.stack) 1) := by
              change EvmYul.swap 1 s1ab = _
              have hsn := Assembly.StackShuffle.swap_snoc
                (state := s1ab) (front := []) (suffix := state1.stack) (top := b) (last := a)
              simpa [hs1abStack] using hsn
            have hSwapStep :
                Block.openRunBody (.push b :: .swap 0 :: rest')
                    { input with slots := .literal a :: input.slots } s1a =
                  Block.openRunBody rest'
                    { input with slots := .literal a :: .literal b :: input.slots }
                    (s1ab.replaceStackAndIncrPC (a :: b :: state1.stack) 1) := by
              rw [openRunBody_push_cons b (.swap 0 :: rest') _ s1a]
              rw [openRunBody_nonprim_cons (by intro op; simp)]
              have hSwType :
                  Instr.type? (.swap 0)
                      { input with slots := .literal b :: .literal a :: input.slots } =
                    some { input with slots := .literal a :: .literal b :: input.slots } := by
                simp [Instr.type?, Shape.get?]
              simp [TypedCfg.Instr.runAt, hSwType, Instr.runState, Option.elim, s1ab, hSwap1]
            let s1b := state1.replaceStackAndIncrPC (state1.stack.push b) (Assembly.pushPcDelta b)
            let s1ba := s1b.replaceStackAndIncrPC (s1b.stack.push a) (Assembly.pushPcDelta a)
            have hLHS :
                Block.openRunBody (.push b :: .push a :: rest') input state1 =
                  Block.openRunBody rest'
                    { input with slots := .literal a :: .literal b :: input.slots }
                    s1ba := by
              rw [openRunBody_push_cons b (.push a :: rest') input state1]
              rw [openRunBody_push_cons a rest' _ s1b]
            have hSame1 :
                SameRuntimeData s1ba
                  (s1ab.replaceStackAndIncrPC (a :: b :: state1.stack) 1) := by
              cases state1
              simp [SameRuntimeData, Assembly.eraseRuntimeControl, s1ba, s1b, s1ab, s1a,
                EvmYul.EVM.State.replaceStackAndIncrPC, EvmYul.EVM.State.incrPC,
                EvmYul.Stack.push]
            have hRest'Type :
                Block.bodyType? rest'
                  { input with slots := .literal a :: .literal b :: input.slots } =
                  some output := by
              have h1 := commutePushesBody_bodyType? rest
                { input with slots := .literal a :: input.slots } output hTailType
              rw [hEq] at h1
              simpa [Block.bodyType?, Instr.type?, Shape.get?] using h1
            have hRest'PC : rest'.Forall Instr.ProgramCounterIndependent := by
              have hp := commutePushesBody_pcIndependent hTailPC
              rw [hEq] at hp
              exact forall_pcIndependent_tail_of_cons (forall_pcIndependent_tail_of_cons hp)
            rw [hSwapStep] at ihRest
            rw [hLHS, hRHS]
            have hCong :=
              InteractionCongruence.Block.openRunBody_runtimeRel
                hRest'Type hRest'PC hSame1
            refine Simulation.Interaction.Rel.mono
              (Simulation.Interaction.Rel.trans hCong ihRest) ?_
            rintro l r ⟨m, ha, hb⟩
            exact runtimeAtRel_trans ha hb
          · -- keep arm
            have hHead :=
              InteractionCongruence.Instr.openRunAt_runtimeRel hHeadType hHeadPC hRel
            unfold InteractionSemantics.Block.openRunBody Control.Block.runBody
            apply Simulation.Interaction.Rel.bind hHead
            intro leftPair rightPair hPair
            rcases leftPair with ⟨leftAfter, leftShape⟩
            rcases rightPair with ⟨rightAfter, rightShape⟩
            rcases hPair with ⟨hS, hSL, hSR⟩
            change SameRuntimeData leftAfter rightAfter at hS
            change leftShape = middle at hSL
            change rightShape = middle at hSR
            subst leftShape; subst rightShape
            exact openRunBody_commutePushes_congr rest middle output
              leftAfter rightAfter hTailType hTailPC hS

/-! ## 2. Guard-free `cancelPostBody` -/

def cancelPostBody : List Instr → List Instr
  | [] => []
  | instr :: rest =>
      match instr, cancelPostBody rest with
      | .push _, .pop :: rest' => rest'
      | instr', tail => instr' :: tail

@[simp] theorem cancelPostBody_nil : cancelPostBody [] = [] := rfl

theorem cancelPostBody_cons (instr : Instr) (rest : List Instr) :
    cancelPostBody (instr :: rest) =
      match instr, cancelPostBody rest with
      | .push _, .pop :: rest' => rest'
      | instr', tail => instr' :: tail := rfl

theorem cancelPostBody_pcIndependent {body : List Instr}
    (hPC : body.Forall Instr.ProgramCounterIndependent) :
    (cancelPostBody body).Forall Instr.ProgramCounterIndependent := by
  induction body with
  | nil => simp
  | cons instr rest ih =>
      have hHead := pcIndependent_head_of_cons hPC
      have hTail := ih (forall_pcIndependent_tail_of_cons hPC)
      rw [cancelPostBody_cons]
      split
      · rename_i v rest' hEq
        rw [hEq] at hTail
        exact forall_pcIndependent_tail_of_cons hTail
      · exact forall_pcIndependent_cons hHead hTail

theorem cancelPostBody_bodyType? :
    ∀ (body : List Instr) (input output : Shape),
      Block.bodyType? body input = some output →
      Block.bodyType? (cancelPostBody body) input = some output
  | [], _, _, h => by simpa using h
  | instr :: rest, input, output, h => by
      cases hHead : instr.type? input with
      | none => simp [Block.bodyType?, hHead] at h
      | some middle =>
          have hTail : Block.bodyType? rest middle = some output := by
            simpa [Block.bodyType?, hHead] using h
          have ih := cancelPostBody_bodyType? rest middle output hTail
          rw [cancelPostBody_cons]
          split
          · rename_i v rest' hEq
            have hMid : middle = { input with slots := .literal v :: input.slots } := by
              simpa [Instr.type?] using hHead.symm
            subst hMid
            rw [hEq] at ih
            simpa [Block.bodyType?, Instr.type?] using ih
          · simpa [Block.bodyType?, hHead] using ih

theorem openRunBody_cancelPost_congr :
    ∀ (body : List Instr) (input output : Shape) (state1 state2 : EVMState),
      Block.bodyType? body input = some output →
      body.Forall Instr.ProgramCounterIndependent →
      SameRuntimeData state1 state2 →
      Simulation.Interaction.Rel (Instr.RuntimeAtRel output)
        (Block.openRunBody (cancelPostBody body) input state1)
        (Block.openRunBody body input state2)
  | [], input, output, state1, state2, hType, _hPC, hRel => by
      have hOut : input = output := by simpa [Block.bodyType?] using hType
      subst hOut
      exact .done (.ok ⟨hRel, rfl, rfl⟩)
  | instr :: rest, input, output, state1, state2, hType, hPC, hRel => by
      cases hHeadType : instr.type? input with
      | none => simp [Block.bodyType?, hHeadType] at hType
      | some middle =>
          have hTailType : Block.bodyType? rest middle = some output := by
            simpa [Block.bodyType?, hHeadType] using hType
          have hHeadPC := pcIndependent_head_of_cons hPC
          have hTailPC := forall_pcIndependent_tail_of_cons hPC
          rw [cancelPostBody_cons]
          split
          · rename_i v rest' hPeep
            have hMiddle : middle = { input with slots := .literal v :: input.slots } := by
              simpa [Instr.type?] using hHeadType.symm
            subst hMiddle
            have hPushRel :
                SameRuntimeData
                  (state1.replaceStackAndIncrPC (state1.stack.push v) (Assembly.pushPcDelta v))
                  (state2.replaceStackAndIncrPC (state2.stack.push v) (Assembly.pushPcDelta v)) :=
              SameRuntimeData.replaceStackAndIncrPC (pcΔ := Assembly.pushPcDelta v) hRel
                (congrArg (fun st => st.push v) (SameRuntimeData.stack_eq hRel))
            obtain ⟨popState1, hPopStep, hPopRel⟩ :=
              pop_after_push_sameRuntimeData state1 v (Assembly.pushPcDelta v)
            have hPopType :
                Instr.type? .pop { input with slots := .literal v :: input.slots } =
                  some input := by simp [Instr.type?]
            have hRestBodyType : Block.bodyType? rest' input = some output := by
              have ihPush := cancelPostBody_bodyType? rest
                { input with slots := .literal v :: input.slots } output hTailType
              rw [hPeep] at ihPush
              simpa [Block.bodyType?, hPopType] using ihPush
            have hRest'PC : rest'.Forall Instr.ProgramCounterIndependent := by
              have hp := cancelPostBody_pcIndependent hTailPC
              rw [hPeep] at hp
              exact forall_pcIndependent_tail_of_cons hp
            have hRHS :
                Block.openRunBody (Instr.push v :: rest) input state2 =
                  Block.openRunBody rest
                    { input with slots := .literal v :: input.slots }
                    (state2.replaceStackAndIncrPC (state2.stack.push v) (Assembly.pushPcDelta v)) :=
              openRunBody_push_cons v rest input state2
            have ihRest :=
              openRunBody_cancelPost_congr rest
                { input with slots := .literal v :: input.slots } output
                (state1.replaceStackAndIncrPC (state1.stack.push v) (Assembly.pushPcDelta v))
                (state2.replaceStackAndIncrPC (state2.stack.push v) (Assembly.pushPcDelta v))
                hTailType hTailPC hPushRel
            rw [hPeep] at ihRest
            have hPopReduce :
                Block.openRunBody (.pop :: rest')
                    { input with slots := .literal v :: input.slots }
                    (state1.replaceStackAndIncrPC (state1.stack.push v) (Assembly.pushPcDelta v)) =
                  Block.openRunBody rest' input popState1 := by
              rw [openRunBody_nonprim_cons (by intro op; simp)]
              simp [TypedCfg.Instr.runAt, hPopType, Instr.runState, Option.elim, hPopStep]
            rw [hPopReduce] at ihRest
            have hCong :=
              InteractionCongruence.Block.openRunBody_runtimeRel
                hRestBodyType hRest'PC hPopRel.symm
            rw [hRHS]
            refine Simulation.Interaction.Rel.mono
              (Simulation.Interaction.Rel.trans hCong ihRest) ?_
            rintro l r ⟨m, ha, hb⟩
            exact runtimeAtRel_trans ha hb
          · have hHead :=
              InteractionCongruence.Instr.openRunAt_runtimeRel hHeadType hHeadPC hRel
            unfold InteractionSemantics.Block.openRunBody Control.Block.runBody
            apply Simulation.Interaction.Rel.bind hHead
            intro leftPair rightPair hPair
            rcases leftPair with ⟨leftAfter, leftShape⟩
            rcases rightPair with ⟨rightAfter, rightShape⟩
            rcases hPair with ⟨hS, hSL, hSR⟩
            change SameRuntimeData leftAfter rightAfter at hS
            change leftShape = middle at hSL
            change rightShape = middle at hSR
            subst leftShape; subst rightShape
            exact openRunBody_cancelPost_congr rest middle output
              leftAfter rightAfter hTailType hTailPC hS

/-! ## 3. Packaged Block & Program Post-Peephole Transform -/

def postPeepholeBody (body : List Instr) : List Instr :=
  cancelPostBody (commutePushesBody body)

def postPeepholeBlock (block : Block) : Block :=
  { block with body := postPeepholeBody block.body }

def postPeepholeProgram (program : Program) : Program :=
  { program with blocks := program.blocks.map postPeepholeBlock }

@[simp] theorem postPeepholeBlock_label (b : Block) :
    (postPeepholeBlock b).label = b.label := rfl
@[simp] theorem postPeepholeBlock_input (b : Block) :
    (postPeepholeBlock b).input = b.input := rfl
@[simp] theorem postPeepholeBlock_output (b : Block) :
    (postPeepholeBlock b).output = b.output := rfl
@[simp] theorem postPeepholeBlock_term (b : Block) :
    (postPeepholeBlock b).term = b.term := rfl
@[simp] theorem postPeepholeBlock_body (b : Block) :
    (postPeepholeBlock b).body = postPeepholeBody b.body := rfl

@[simp] theorem postPeepholeProgram_entry (p : Program) :
    (postPeepholeProgram p).entry = p.entry := rfl
@[simp] theorem postPeepholeProgram_blocks (p : Program) :
    (postPeepholeProgram p).blocks = p.blocks.map postPeepholeBlock := rfl

theorem findBlock?_postPeepholeProgram (program : Program) (label : Label) :
    (postPeepholeProgram program).findBlock? label =
      (program.findBlock? label).map postPeepholeBlock := by
  simp only [postPeepholeProgram, Program.findBlock?]
  induction program.blocks with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.find?_cons, postPeepholeBlock_label]
      by_cases h : (b.label == label) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, if_false]; exact ih

theorem postPeepholeProgram_programCounterIndependent {program : Program}
    (h : program.ProgramCounterIndependent) :
    (postPeepholeProgram program).ProgramCounterIndependent := by
  unfold Program.ProgramCounterIndependent at h ⊢
  rw [postPeepholeProgram_blocks]
  rw [List.forall_iff_forall_mem] at h ⊢
  intro b hb
  rw [List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  have hb0Ind := h b0 hb0
  unfold Block.ProgramCounterIndependent at hb0Ind ⊢
  exact cancelPostBody_pcIndependent (commutePushesBody_pcIndependent hb0Ind)

theorem labelShape?_postPeepholeProgram (program : Program) (label : Label) :
    (postPeepholeProgram program).labelShape? label =
      program.labelShape? label := by
  unfold Program.labelShape?
  rw [findBlock?_postPeepholeProgram]
  cases program.findBlock? label <;> rfl

theorem terminator_type?_postPeepholeProgram (program : Program) (shape : Shape)
    (term : Terminator) :
    term.type? (postPeepholeProgram program) shape =
      term.type? program shape := by
  unfold Terminator.type?
  rw [show (postPeepholeProgram program).labelShape? = program.labelShape? from
    funext (labelShape?_postPeepholeProgram program)]

theorem emittedLabels_postPeepholeProgram (program : Program) :
    (postPeepholeProgram program).EmittedLabels = program.EmittedLabels := by
  unfold Program.EmittedLabels
  rw [postPeepholeProgram_blocks, List.flatMap_map]
  rfl

theorem postPeepholeProgram_wellTyped {program : Program}
    (h : program.WellTyped) :
    (postPeepholeProgram program).WellTyped := by
  obtain ⟨hUnique, hBlocks, hEntry, hEmitted⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Program.LabelsUnique at hUnique ⊢
    rw [postPeepholeProgram_blocks, List.pairwise_map]
    refine hUnique.imp ?_
    intro a b hab
    simpa only [postPeepholeBlock_label] using hab
  · unfold Program.AllBlocksTyped
    rw [postPeepholeProgram_blocks, List.forall_iff_forall_mem]
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    have hb0T := (List.forall_iff_forall_mem.mp hBlocks) b0 hb0
    refine ⟨?_, ?_⟩
    · simp only [postPeepholeBlock_body, postPeepholeBlock_input, postPeepholeBlock_output]
      exact cancelPostBody_bodyType? _ _ _
        (commutePushesBody_bodyType? _ _ _ hb0T.1)
    · simp only [postPeepholeBlock_output, postPeepholeBlock_term]
      rw [terminator_type?_postPeepholeProgram]
      exact hb0T.2
  · rw [postPeepholeProgram_entry, findBlock?_postPeepholeProgram]
    cases hFind : program.findBlock? program.entry with
    | none => exact absurd hFind hEntry
    | some _ => simp
  · unfold Program.EmittedLabelsUnique
    rw [emittedLabels_postPeepholeProgram]
    exact hEmitted

theorem openRun_postPeepholeBlock_congr
    (block : Block) {program : Program}
    (hBlockTyped : block.WellTyped program)
    (hBlockIndep : block.ProgramCounterIndependent)
    {state1 state2 : EVMState}
    (hRel : SameRuntimeData state1 state2) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Block.openRun block state1)
      (InteractionSemantics.Block.openRun (postPeepholeBlock block) state2) := by
  have hComm := openRunBody_commutePushes_congr block.body block.input block.output
    state2 state1 hBlockTyped.1 hBlockIndep hRel.symm
  have hCommType :
      Block.bodyType? (commutePushesBody block.body) block.input = some block.output :=
    commutePushesBody_bodyType? block.body block.input block.output hBlockTyped.1
  have hCommPC := commutePushesBody_pcIndependent hBlockIndep
  have hCanc := openRunBody_cancelPost_congr (commutePushesBody block.body)
    block.input block.output state2 state2 hCommType hCommPC (SameRuntimeData.refl state2)
  have hBodyFlip := Simulation.Interaction.Rel.trans hCanc hComm
  have hBody :
      Simulation.Interaction.Rel (Instr.RuntimeAtRel block.output)
        (Block.openRunBody block.body block.input state1)
        (Block.openRunBody (postPeepholeBody block.body) block.input state2) := by
    refine Simulation.Interaction.Rel.mono hBodyFlip.symm ?_
    rintro l r ⟨m, hm1, hm2⟩
    cases hm1 with
    | error he1 => cases hm2 with | error he2 => exact .error (he2.symm.trans he1.symm)
    | ok ho1 =>
        cases hm2 with
        | ok ho2 =>
            exact .ok ⟨SameRuntimeData.trans ho2.1.symm ho1.1.symm, ho2.2.2, ho1.2.1⟩
  unfold InteractionSemantics.Block.openRun Control.Block.run
  simp only [postPeepholeBlock_body, postPeepholeBlock_input,
    postPeepholeBlock_output, postPeepholeBlock_term]
  apply Simulation.Interaction.Rel.bind hBody
  intro leftPair rightPair hPair
  rcases leftPair with ⟨leftAfter, leftShape⟩
  rcases rightPair with ⟨rightAfter, rightShape⟩
  rcases hPair with ⟨hS, hSL, hSR⟩
  change SameRuntimeData leftAfter rightAfter at hS
  change leftShape = block.output at hSL
  change rightShape = block.output at hSR
  subst leftShape; subst rightShape
  simp only [↓reduceIte]
  have hTerm := InteractionCongruence.Block.runTermChecked_runtimeRel
    (shape := block.output) (term := block.term) hS
  cases hLeft : TypedCfg.Block.runTermChecked block.output block.term leftAfter <;>
    cases hRight : TypedCfg.Block.runTermChecked block.output block.term rightAfter <;>
    simp [hLeft, hRight] at hTerm ⊢
  all_goals exact .done hTerm

theorem openStep_postPeepholeProgram_congr
    {program : Program} {label : Label}
    {state1 state2 : EVMState}
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hRel : SameRuntimeData state1 state2) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Program.openStep program label state1)
      (InteractionSemantics.Program.openStep (postPeepholeProgram program) label state2) := by
  unfold InteractionSemantics.Program.openStep Control.Program.step
  rw [findBlock?_postPeepholeProgram]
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
      exact openRun_postPeepholeBlock_congr block hBlockTyped hBlockIndep hRel

@[irreducible] def seamSteps : Nat := 16

abbrev stage1Program (program : Program) : Program :=
  MetadataStrip.stripAllBlocksProgram (postPeepholeProgram (postPeepholeProgram program))

abbrev stage2Program (program : Program) : Program :=
  ReturnDispatchOpt.optimizeProgram (stage1Program program)

abbrev preSeamProgram (program : Program) : Program :=
  MetadataStrip.stripAllBlocksProgram (postPeepholeProgram (postPeepholeProgram (stage2Program program)))

@[simp] theorem stage1Program_entry (program : Program) :
    (stage1Program program).entry = program.entry := by
  simp [stage1Program]

@[simp] theorem stage2Program_entry (program : Program) :
    (stage2Program program).entry = program.entry := by
  simp [stage2Program]

@[simp] theorem preSeamProgram_entry (program : Program) :
    (preSeamProgram program).entry = program.entry := by
  simp [preSeamProgram]

def checkedPostCleanProgram (program : Program) : Program :=
  if program.wellTyped? && program.programCounterIndependent? then
    postPeepholeProgram (postPeepholeProgram (SeamPushPop.seamIter seamSteps (preSeamProgram program)))
  else
    { entry := program.entry, blocks := [] }

@[simp] theorem checkedPostCleanProgram_entry (program : Program) :
    (checkedPostCleanProgram program).entry = program.entry := by
  unfold checkedPostCleanProgram
  by_cases h : (program.wellTyped? && program.programCounterIndependent?) = true
  · rw [if_pos h]; simp
  · rw [if_neg h]

theorem checkedPostCleanProgram_wellTyped_parts {program : Program}
    (hTypedOut : (checkedPostCleanProgram program).WellTyped) :
    program.WellTyped ∧
      program.ProgramCounterIndependent ∧
      checkedPostCleanProgram program =
        postPeepholeProgram (postPeepholeProgram (SeamPushPop.seamIter seamSteps (preSeamProgram program))) := by
  unfold checkedPostCleanProgram at hTypedOut ⊢
  by_cases hCond :
      (program.wellTyped? && program.programCounterIndependent?) = true
  · rw [if_pos hCond]
    have hBoth :
        program.wellTyped? = true ∧
          program.programCounterIndependent? = true := by
      simpa [Bool.and_eq_true] using hCond
    exact ⟨Program.wellTyped_of_check hBoth.1,
      Program.programCounterIndependent_of_check hBoth.2, rfl⟩
  · rw [if_neg hCond] at hTypedOut
    exact False.elim (hTypedOut.2.2.1 rfl)

def CheckedPostStepRel (program : Program) (label : Label) (st1 st2 : EVMState) : Prop :=
  ∃ r1 r2 mid1 mid2,
    SameRuntimeData st1 r1 ∧
    ReturnDispatchOpt.OptimizeStepRel (stage1Program program) label r1 r2 ∧
    SameRuntimeData r2 mid1 ∧
    SeamPushPop.SeamIterStepRel seamSteps (preSeamProgram program) label mid1 mid2 ∧
    SameRuntimeData mid2 st2

theorem checkedPostStepRel_entry (program : Program) (st : EVMState) :
    CheckedPostStepRel program program.entry st st :=
  ⟨st, st, st, st,
    SameRuntimeData.refl st,
    by simpa using ReturnDispatchOpt.optimizeStepRel_entry (stage1Program program) st,
    SameRuntimeData.refl st,
    by simpa using SeamPushPop.seamIterStepRel_entry seamSteps (preSeamProgram program) st,
    SameRuntimeData.refl st⟩

def CheckedPostOutcomeRel (program : Program) :
    Except EVMException Outcome → Except EVMException Outcome → Prop :=
  fun o1 o2 =>
    (∃ next s1 s2,
      o1 = .ok (.jump next s1) ∧
      o2 = .ok (.jump next s2) ∧
      CheckedPostStepRel program next s1 s2) ∨
    (InteractionCongruence.Block.RuntimeOutcomeRel o1 o2 ∧
      ∀ next s, o1 ≠ .ok (.jump next s))

private theorem compose_post_3 {p : Program}
    (hWT : p.WellTyped) (hPC : p.ProgramCounterIndependent)
    {label : Label} {s1 s2 : EVMState} (hRel : SameRuntimeData s1 s2) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Program.openStep p label s1)
      (InteractionSemantics.Program.openStep
        (MetadataStrip.stripAllBlocksProgram (postPeepholeProgram (postPeepholeProgram p)))
        label s2) := by
  have hWT1 := postPeepholeProgram_wellTyped hWT
  have hPC1 := postPeepholeProgram_programCounterIndependent hPC
  have hWT2 := postPeepholeProgram_wellTyped hWT1
  have hPC2 := postPeepholeProgram_programCounterIndependent hPC1
  have h1 := openStep_postPeepholeProgram_congr (label := label) hWT hPC hRel
  have h2 := openStep_postPeepholeProgram_congr (label := label) hWT1 hPC1 (SameRuntimeData.refl s2)
  have h3 := MetadataStrip.openStep_stripAllBlocksProgram_congr (label := label)
    hWT2 hPC2 (SameRuntimeData.refl s2)
  refine Simulation.Interaction.Rel.mono
    (Simulation.Interaction.Rel.trans (Simulation.Interaction.Rel.trans h1 h2) h3) ?_
  rintro l r ⟨m2, ⟨m1, ha, hb⟩, hc⟩
  exact runtimeOutcomeRel_trans (runtimeOutcomeRel_trans ha hb) hc

theorem openStep_checkedPostCleanProgram_congr
    {program : Program} {label : Label}
    {state1 state2 : EVMState}
    (hTypedOut : (checkedPostCleanProgram program).WellTyped)
    (hStep : CheckedPostStepRel program label state1 state2) :
    Simulation.Interaction.Rel (CheckedPostOutcomeRel program)
      (InteractionSemantics.Program.openStep program label state1)
      (InteractionSemantics.Program.openStep
        (checkedPostCleanProgram program) label state2) := by
  obtain ⟨hWT, hPC, hEq⟩ := checkedPostCleanProgram_wellTyped_parts hTypedOut
  rcases hStep with ⟨r1, r2, mid1, mid2, hSR1, hRetStep, hSR2, hSeamStep, hS2⟩
  rw [hEq]
  have hWTS1 : (stage1Program program).WellTyped :=
    MetadataStrip.stripAllBlocksProgram_wellTyped
      (postPeepholeProgram_wellTyped (postPeepholeProgram_wellTyped hWT))
  have hPCS1 : (stage1Program program).ProgramCounterIndependent :=
    MetadataStrip.stripAllBlocksProgram_programCounterIndependent
      (postPeepholeProgram_programCounterIndependent
        (postPeepholeProgram_programCounterIndependent hPC))
  have hWTS2 : (stage2Program program).WellTyped :=
    ReturnDispatchOpt.optimizeProgram_wellTyped hWTS1
  have hPCS2 : (stage2Program program).ProgramCounterIndependent :=
    ReturnDispatchOpt.optimizeProgram_programCounterIndependent hPCS1
  have hWTPre : (preSeamProgram program).WellTyped :=
    MetadataStrip.stripAllBlocksProgram_wellTyped
      (postPeepholeProgram_wellTyped (postPeepholeProgram_wellTyped hWTS2))
  have hPCPre : (preSeamProgram program).ProgramCounterIndependent :=
    MetadataStrip.stripAllBlocksProgram_programCounterIndependent
      (postPeepholeProgram_programCounterIndependent
        (postPeepholeProgram_programCounterIndependent hPCS2))
  have hStage1 := compose_post_3 hWT hPC (label := label) hSR1
  have hStage2 := ReturnDispatchOpt.openStep_optimizeProgram_congr hWTS1 hPCS1 hRetStep
  have hMid := compose_post_3 hWTS2 hPCS2 (label := label) hSR2
  have hSeam := SeamPushPop.openStep_seamIter_congr seamSteps hWTPre hPCPre hSeamStep
  have hWTSeam := SeamPushPop.seamIter_wellTyped seamSteps hWTPre
  have hPCSeam := SeamPushPop.seamIter_programCounterIndependent seamSteps hPCPre
  have hPost1 := openStep_postPeepholeProgram_congr (label := label) hWTSeam hPCSeam hS2
  have hPost2 := openStep_postPeepholeProgram_congr (label := label)
    (postPeepholeProgram_wellTyped hWTSeam)
    (postPeepholeProgram_programCounterIndependent hPCSeam)
    (SameRuntimeData.refl state2)
  have hPost :
      Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
        (InteractionSemantics.Program.openStep (SeamPushPop.seamIter seamSteps (preSeamProgram program)) label mid2)
        (InteractionSemantics.Program.openStep
          (postPeepholeProgram (postPeepholeProgram (SeamPushPop.seamIter seamSteps (preSeamProgram program))))
          label state2) := by
    refine Simulation.Interaction.Rel.mono
      (Simulation.Interaction.Rel.trans hPost1 hPost2) ?_
    rintro l r ⟨m, ha, hb⟩
    exact runtimeOutcomeRel_trans ha hb
  have hLeftHalf := Simulation.Interaction.Rel.trans hStage1 hStage2
  have hRightHalf := Simulation.Interaction.Rel.trans (Simulation.Interaction.Rel.trans hMid hSeam) hPost
  refine Simulation.Interaction.Rel.mono
    (Simulation.Interaction.Rel.trans hLeftHalf hRightHalf) ?_
  rintro o1 o6 ⟨o3, ⟨o2, hO12, hO23⟩, ⟨o5, ⟨o4, hO34, hO45⟩, hO56⟩⟩
  rcases hO23 with ⟨next, r1Next, r2Next, ho2Eq, ho3Eq, hNextRet⟩ | ⟨hR23, hNotJ2⟩
  · rw [ho2Eq] at hO12
    rw [ho3Eq] at hO34
    cases hO12 with
    | ok hOut12 =>
        cases hOut12 with
        | jump _ hS12 =>
            rename_i s1Next
            cases hO34 with
            | ok hOut34 =>
                cases hOut34 with
                | jump _ hS34 =>
                    rename_i m1Next
                    rcases hO45 with ⟨next', m1Next', m2Next, ho4Eq, ho5Eq, hNextSeam⟩ | ⟨_, hNotJ4⟩
                    · cases ho4Eq
                      rw [ho5Eq] at hO56
                      cases hO56 with
                      | ok hOut56 =>
                          cases hOut56 with
                          | jump _ hS56 =>
                              rename_i s6Next
                              exact Or.inl ⟨next, s1Next, s6Next, rfl, rfl,
                                ⟨r1Next, r2Next, m1Next, m2Next,
                                  hS12, hNextRet, hS34, hNextSeam, hS56⟩⟩
                    · exact False.elim (hNotJ4 next m1Next rfl)
  · rcases hO45 with ⟨next', m1Next', _, ho4Eq, _, _⟩ | ⟨hR45, _⟩
    · rw [ho4Eq] at hO34
      cases hO34 with
      | ok hOut34 =>
          cases hOut34 with
          | jump _ _ =>
              rename_i r2Next'
              cases hR23 with
              | ok hOut23 =>
                  cases hOut23 with
                  | jump _ _ => exact False.elim (hNotJ2 next' _ rfl)
    · refine Or.inr ⟨runtimeOutcomeRel_trans
        (runtimeOutcomeRel_trans
          (runtimeOutcomeRel_trans (runtimeOutcomeRel_trans hO12 hR23) hO34) hR45) hO56, ?_⟩
      intro next s ho1
      rw [ho1] at hO12
      cases hO12 with
      | ok hOut12 =>
          cases hOut12 with
          | jump _ _ => exact hNotJ2 next _ rfl

/-! ## 4. Standalone Single-Block Virtual-Stack Optimization -/

def blockPcIndependent? (block : Block) : Bool :=
  block.body.all fun instr =>
    match instr with
    | .prim .pc => false
    | _ => true

theorem blockPcIndependent_of_check {block : Block}
    (h : blockPcIndependent? block = true) :
    block.ProgramCounterIndependent := by
  unfold blockPcIndependent? at h
  unfold Block.ProgramCounterIndependent
  rw [List.forall_iff_forall_mem]
  intro instr hMem
  have hOne := (List.all_eq_true.mp h) instr hMem
  cases instr with
  | prim op =>
      unfold Instr.ProgramCounterIndependent Instr.effects Effects.ofPrim
      cases op <;> simp at hOne ⊢
  | _ => trivial

def hasSingleShuffleCand (block : Block) : Bool :=
  block.body.any fun instr =>
    match instr with
    | .dup _ | .swap _ | .pop => true
    | _ => false

def singleCandidateBlock? (block : Block) : Option Block := do
  if VirtualStack.hasRuntimeEvent block then pure () else none
  if hasSingleShuffleCand block then pure () else none
  let candidates ← VirtualStack.candidate? [block]
  match candidates with
  | [target] =>
      let _ ← VirtualStack.certify? [block] [target]
      if target.label = block.label ∧
          target.term = block.term ∧
          target.input = block.input ∧
          target.output = block.output ∧
          Block.bodyType? target.body block.input = some block.output ∧
          blockPcIndependent? target = true ∧
          VirtualStack.blocksBetter [target] [block] = true ∧
          VirtualStack.blocksCost [target] ≤ VirtualStack.blocksCost [block] then
        some target
      else
        none
  | _ => none

def canonSingleBlock (block : Block) : Block :=
  (singleCandidateBlock? block).getD block

def canonSinglesProgram (program : Program) : Program :=
  { program with blocks := program.blocks.map canonSingleBlock }

theorem singleCandidateBlock?_parts {block target : Block}
    (h : singleCandidateBlock? block = some target) :
    VirtualStack.hasRuntimeEvent block = true ∧
      (∃ cert, VirtualStack.certify? [block] [target] = some cert) ∧
      target.label = block.label ∧
      target.term = block.term ∧
      target.input = block.input ∧
      target.output = block.output ∧
      Block.bodyType? target.body block.input = some block.output ∧
      target.ProgramCounterIndependent := by
  unfold singleCandidateBlock? at h
  cases hEv : VirtualStack.hasRuntimeEvent block with
  | false => simp [hEv] at h
  | true =>
      simp only [hEv, if_true, pure_bind] at h
      cases hShuf : hasSingleShuffleCand block with
      | false => simp [hShuf] at h
      | true =>
          simp only [hShuf, if_true, pure_bind] at h
          cases hCand : VirtualStack.candidate? [block] with
      | none => simp [hCand] at h
      | some cands =>
          simp only [hCand, Bind.bind, Option.bind] at h
          cases cands with
          | nil => simp at h
          | cons cand rest =>
              cases rest with
              | cons _ _ => simp at h
              | nil =>
                  cases hCert : VirtualStack.certify? [block] [cand] with
                  | none => simp [hCert] at h
                  | some cert =>
                      simp only [hCert] at h
                      split at h
                      · rename_i hCond
                        have hEq := Option.some.inj h
                        subst hEq
                        exact ⟨rfl, ⟨cert, hCert⟩, hCond.1, hCond.2.1,
                          hCond.2.2.1, hCond.2.2.2.1, hCond.2.2.2.2.1,
                          blockPcIndependent_of_check hCond.2.2.2.2.2.1⟩
                      · simp at h

@[simp] theorem canonSingleBlock_label (b : Block) :
    (canonSingleBlock b).label = b.label := by
  unfold canonSingleBlock
  cases h : singleCandidateBlock? b with
  | none => rfl
  | some t => exact (singleCandidateBlock?_parts h).2.2.1

@[simp] theorem canonSingleBlock_term (b : Block) :
    (canonSingleBlock b).term = b.term := by
  unfold canonSingleBlock
  cases h : singleCandidateBlock? b with
  | none => rfl
  | some t => exact (singleCandidateBlock?_parts h).2.2.2.1

@[simp] theorem canonSingleBlock_input (b : Block) :
    (canonSingleBlock b).input = b.input := by
  unfold canonSingleBlock
  cases h : singleCandidateBlock? b with
  | none => rfl
  | some t => exact (singleCandidateBlock?_parts h).2.2.2.2.1

@[simp] theorem canonSingleBlock_output (b : Block) :
    (canonSingleBlock b).output = b.output := by
  unfold canonSingleBlock
  cases h : singleCandidateBlock? b with
  | none => rfl
  | some t => exact (singleCandidateBlock?_parts h).2.2.2.2.2.1

@[simp] theorem canonSinglesProgram_entry (p : Program) :
    (canonSinglesProgram p).entry = p.entry := rfl

@[simp] theorem canonSinglesProgram_blocks (p : Program) :
    (canonSinglesProgram p).blocks = p.blocks.map canonSingleBlock := rfl

theorem findBlock?_canonSinglesProgram (program : Program) (label : Label) :
    (canonSinglesProgram program).findBlock? label =
      (program.findBlock? label).map canonSingleBlock := by
  simp only [canonSinglesProgram, Program.findBlock?]
  induction program.blocks with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.map_cons, List.find?_cons, canonSingleBlock_label]
      by_cases h : (b.label == label) = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, if_false]; exact ih

theorem hasRuntimeEvent_of_canonSingleBlock {b : Block}
    (h : VirtualStack.hasRuntimeEvent (canonSingleBlock b) = true) :
    VirtualStack.hasRuntimeEvent b = true := by
  unfold canonSingleBlock at h
  cases hCand : singleCandidateBlock? b with
  | none => simpa [hCand] using h
  | some t => exact (singleCandidateBlock?_parts hCand).1

theorem canonSinglesProgram_programCounterIndependent {program : Program}
    (h : program.ProgramCounterIndependent) :
    (canonSinglesProgram program).ProgramCounterIndependent := by
  unfold Program.ProgramCounterIndependent at h ⊢
  rw [canonSinglesProgram_blocks]
  rw [List.forall_iff_forall_mem] at h ⊢
  intro b hb
  rw [List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  unfold canonSingleBlock
  cases hCand : singleCandidateBlock? b0 with
  | none => exact h b0 hb0
  | some t => exact (singleCandidateBlock?_parts hCand).2.2.2.2.2.2.2

theorem labelShape?_canonSinglesProgram (program : Program) (label : Label) :
    (canonSinglesProgram program).labelShape? label =
      program.labelShape? label := by
  unfold Program.labelShape?
  rw [findBlock?_canonSinglesProgram]
  cases program.findBlock? label with
  | none => rfl
  | some block => simp [Option.map]

theorem terminator_type?_canonSinglesProgram (program : Program) (shape : Shape)
    (term : Terminator) :
    term.type? (canonSinglesProgram program) shape =
      term.type? program shape := by
  unfold Terminator.type?
  rw [show (canonSinglesProgram program).labelShape? = program.labelShape? from
    funext (labelShape?_canonSinglesProgram program)]

theorem emittedLabels_canonSinglesProgram (program : Program) :
    (canonSinglesProgram program).EmittedLabels = program.EmittedLabels := by
  unfold Program.EmittedLabels
  rw [canonSinglesProgram_blocks, List.flatMap_map]
  congr 1
  funext b
  simp only [Function.comp_apply, canonSingleBlock_label, canonSingleBlock_term]

theorem canonSinglesProgram_wellTyped {program : Program}
    (h : program.WellTyped) :
    (canonSinglesProgram program).WellTyped := by
  obtain ⟨hUnique, hBlocks, hEntry, hEmitted⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Program.LabelsUnique at hUnique ⊢
    rw [canonSinglesProgram_blocks, List.pairwise_map]
    refine hUnique.imp ?_
    intro a b hab
    simpa only [canonSingleBlock_label] using hab
  · unfold Program.AllBlocksTyped
    rw [canonSinglesProgram_blocks, List.forall_iff_forall_mem]
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    have hb0T := (List.forall_iff_forall_mem.mp hBlocks) b0 hb0
    refine ⟨?_, ?_⟩
    · unfold canonSingleBlock
      cases hCand : singleCandidateBlock? b0 with
      | none => exact hb0T.1
      | some t =>
          have hp := singleCandidateBlock?_parts hCand
          simp only [Option.getD_some]
          rw [hp.2.2.2.2.1, hp.2.2.2.2.2.1]
          exact hp.2.2.2.2.2.2.1
    · simp only [canonSingleBlock_output, canonSingleBlock_term]
      rw [terminator_type?_canonSinglesProgram]
      exact hb0T.2
  · rw [canonSinglesProgram_entry, findBlock?_canonSinglesProgram]
    cases hFind : program.findBlock? program.entry with
    | none => exact absurd hFind hEntry
    | some _ => simp
  · unfold Program.EmittedLabelsUnique
    rw [emittedLabels_canonSinglesProgram]
    exact hEmitted

theorem certifySingle_trace_sound {source target : Block} {cert : VirtualStack.Certificate}
    (hCert : VirtualStack.certify? [source] [target] = some cert) :
    ∃ sourceFinal targetFinal,
      VirtualStack.traceBody source.body
          { stack := List.range source.input.length
            nextAtom := source.input.length } = some sourceFinal ∧
        VirtualStack.traceBody target.body
          { stack := List.range source.input.length
            nextAtom := source.input.length } = some targetFinal ∧
        sourceFinal.events = targetFinal.events ∧
        sourceFinal.nextAtom = targetFinal.nextAtom ∧
        sourceFinal.stack = targetFinal.stack := by
  unfold VirtualStack.certify? at hCert
  simp only [List.head?_cons, Option.bind_some, List.length_range,
    VirtualStack.certifyBlocks?] at hCert
  split at hCert
  · simp only [pure_bind] at hCert
    cases hS :
        VirtualStack.traceBody source.body
          { stack := List.range source.input.length
            nextAtom := source.input.length } with
    | none => simp [hS] at hCert
    | some sAfter =>
        cases hT :
            VirtualStack.traceBody target.body
              { stack := List.range source.input.length
                nextAtom := source.input.length } with
        | none => simp [hS, hT] at hCert
        | some tAfter =>
            by_cases hEv : sAfter.events = tAfter.events ∧ sAfter.nextAtom = tAfter.nextAtom
            · simp [hS, hT, hEv] at hCert
              exact ⟨sAfter, tAfter, rfl, rfl, hEv.1, hEv.2, hCert.1⟩
            · simp [hS, hT, hEv] at hCert
  · simp at hCert

theorem openRun_canonSingleBlock_congr
    (block : Block) {program : Program}
    (hBlockTyped : block.WellTyped program)
    (hBlockIndep : block.ProgramCounterIndependent)
    {state1 state2 : EVMState}
    (hRel : SameRuntimeData state1 state2)
    (hReal :
      VirtualStack.hasRuntimeEvent block = true →
        StackRealizes block.input state1) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Block.openRun block state1)
      (InteractionSemantics.Block.openRun (canonSingleBlock block) state2) := by
  unfold canonSingleBlock
  cases hCand : singleCandidateBlock? block with
  | none =>
      simp only [Option.getD_none]
      exact InteractionCongruence.Block.openRun_runtimeRel
        hBlockTyped hBlockIndep hRel
  | some target =>
      simp only [Option.getD_some]
      obtain ⟨hEv, ⟨cert, hCert⟩, _hLbl, hTermEq, hInEq, hOutEq, hTgtType, _hTgtPC⟩ :=
        singleCandidateBlock?_parts hCand
      obtain ⟨sFinal, tFinal, hSTrace, hTTrace, hEvents, _hNext, hStackEq⟩ :=
        certifySingle_trace_sound hCert
      have hCount : block.input.length ≤ state1.stack.length := hReal hEv
      obtain ⟨values, hidden, hValuesLen, hTable⟩ :=
        VirtualStack.TableStateRel.range_of_sameRuntimeData
          block.input.length hCount hRel
      have hTgtType' : Block.bodyType? target.body target.input = some target.output := by
        rw [hInEq, hOutEq]; exact hTgtType
      have hBody :=
        VirtualStack.openRunBody_trace_pair block.body target.body
          hSTrace hTTrace rfl hEvents hValuesLen.symm hValuesLen.symm
          (by simpa [hValuesLen] using VirtualStack.atomsBelow_range block.input.length)
          (by simpa [hValuesLen] using VirtualStack.atomsBelow_range block.input.length)
          hTable hBlockTyped.1 hTgtType'
      unfold InteractionSemantics.Block.openRun Control.Block.run
      apply Simulation.Interaction.Rel.bind hBody
      intro leftPair rightPair hPost
      rcases leftPair with ⟨leftAfter, leftShape⟩
      rcases rightPair with ⟨rightAfter, rightShape⟩
      rcases hPost with ⟨⟨afterValues, _hLen, _hNextA, hAfterTable⟩, hSL, hSR⟩
      have hResync : SameRuntimeData leftAfter rightAfter :=
        VirtualStack.TableStateRel.resync (by simpa [hStackEq] using hAfterTable)
      change leftShape = block.output at hSL
      change rightShape = target.output at hSR
      subst leftShape; subst rightShape
      simp only [hOutEq, hTermEq, ↓reduceIte]
      have hTerm := InteractionCongruence.Block.runTermChecked_runtimeRel
        (shape := block.output) (term := block.term) hResync
      cases hLeft : TypedCfg.Block.runTermChecked block.output block.term leftAfter <;>
        cases hRight : TypedCfg.Block.runTermChecked block.output block.term rightAfter <;>
        simp [hLeft, hRight] at hTerm ⊢
      all_goals exact .done hTerm

theorem openStep_canonSinglesProgram_congr
    {program : Program} {label : Label}
    {state1 state2 : EVMState}
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hRel : SameRuntimeData state1 state2)
    (hReal : ∀ block, program.findBlock? label = some block →
      VirtualStack.hasRuntimeEvent block = true →
      StackRealizes block.input state1) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Program.openStep program label state1)
      (InteractionSemantics.Program.openStep (canonSinglesProgram program) label state2) := by
  unfold InteractionSemantics.Program.openStep Control.Program.step
  rw [findBlock?_canonSinglesProgram]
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
      exact openRun_canonSingleBlock_congr block hBlockTyped hBlockIndep hRel
        (hReal block hFind)

def canonSingleBlockMode (useOpt : Bool) (block : Block) : Block :=
  if useOpt then canonSingleBlock block else block

def canonSinglesProgramMode (useOpt : Bool) (program : Program) : Program :=
  if useOpt then canonSinglesProgram program else program

@[simp] theorem canonSingleBlockMode_input (useOpt : Bool) (b : Block) :
    (canonSingleBlockMode useOpt b).input = b.input := by
  cases useOpt <;> simp [canonSingleBlockMode]

@[simp] theorem canonSinglesProgramMode_entry (useOpt : Bool) (p : Program) :
    (canonSinglesProgramMode useOpt p).entry = p.entry := by
  cases useOpt <;> simp [canonSinglesProgramMode]

theorem findBlock?_canonSinglesProgramMode (useOpt : Bool) (program : Program) (label : Label) :
    (canonSinglesProgramMode useOpt program).findBlock? label =
      (program.findBlock? label).map (canonSingleBlockMode useOpt) := by
  cases useOpt with
  | true => simpa [canonSinglesProgramMode, canonSingleBlockMode] using findBlock?_canonSinglesProgram program label
  | false => cases h : program.findBlock? label <;> simp [canonSinglesProgramMode, canonSingleBlockMode, h]

theorem hasRuntimeEvent_of_canonSingleBlockMode {useOpt : Bool} {b : Block}
    (h : VirtualStack.hasRuntimeEvent (canonSingleBlockMode useOpt b) = true) :
    VirtualStack.hasRuntimeEvent b = true := by
  cases useOpt with
  | true => exact hasRuntimeEvent_of_canonSingleBlock (by simpa [canonSingleBlockMode] using h)
  | false => simpa [canonSingleBlockMode] using h

theorem canonSinglesProgramMode_wellTyped {useOpt : Bool} {program : Program}
    (h : program.WellTyped) :
    (canonSinglesProgramMode useOpt program).WellTyped := by
  cases useOpt with
  | true => exact canonSinglesProgram_wellTyped h
  | false => exact h

theorem canonSinglesProgramMode_programCounterIndependent {useOpt : Bool} {program : Program}
    (h : program.ProgramCounterIndependent) :
    (canonSinglesProgramMode useOpt program).ProgramCounterIndependent := by
  cases useOpt with
  | true => exact canonSinglesProgram_programCounterIndependent h
  | false => exact h

theorem openStep_canonSinglesProgramMode_congr
    {useOpt : Bool} {program : Program} {label : Label}
    {state1 state2 : EVMState}
    (hTyped : program.WellTyped)
    (hIndependent : program.ProgramCounterIndependent)
    (hRel : SameRuntimeData state1 state2)
    (hReal : ∀ block, program.findBlock? label = some block →
      VirtualStack.hasRuntimeEvent block = true →
      StackRealizes block.input state1) :
    Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Program.openStep program label state1)
      (InteractionSemantics.Program.openStep (canonSinglesProgramMode useOpt program) label state2) := by
  cases useOpt with
  | true => exact openStep_canonSinglesProgram_congr hTyped hIndependent hRel hReal
  | false => exact InteractionCongruence.Program.openStep_runtimeRel hTyped hIndependent hRel

def checkedPostCleanProgramMode (useOpt : Bool) (program : Program) : Program :=
  if useOpt then
    checkedPostCleanProgram program
  else if program.wellTyped? && program.programCounterIndependent? then
    program
  else
    { entry := program.entry, blocks := [] }

@[simp] theorem checkedPostCleanProgramMode_entry (useOpt : Bool) (program : Program) :
    (checkedPostCleanProgramMode useOpt program).entry = program.entry := by
  cases useOpt with
  | true => exact checkedPostCleanProgram_entry program
  | false =>
      simp only [checkedPostCleanProgramMode, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl

theorem checkedPostCleanProgramMode_wellTyped_first {useOpt : Bool} {program : Program}
    (hTypedOut : (checkedPostCleanProgramMode useOpt program).WellTyped) :
    program.WellTyped := by
  cases useOpt with
  | true => exact (checkedPostCleanProgram_wellTyped_parts hTypedOut).1
  | false =>
      simp only [checkedPostCleanProgramMode, Bool.false_eq_true, ↓reduceIte] at hTypedOut
      by_cases hCond : (program.wellTyped? && program.programCounterIndependent?) = true
      · rw [if_pos hCond] at hTypedOut; exact hTypedOut
      · rw [if_neg hCond] at hTypedOut; exact False.elim (hTypedOut.2.2.1 rfl)

def CheckedPostStepRelMode (useOpt : Bool) (program : Program) (label : Label) (st1 st2 : EVMState) : Prop :=
  if useOpt then CheckedPostStepRel program label st1 st2 else SameRuntimeData st1 st2

theorem checkedPostStepRelMode_entry (useOpt : Bool) (program : Program) (st : EVMState) :
    CheckedPostStepRelMode useOpt program program.entry st st := by
  cases useOpt with
  | true => exact checkedPostStepRel_entry program st
  | false => exact SameRuntimeData.refl st

def CheckedPostOutcomeRelMode (useOpt : Bool) (program : Program) :
    Except EVMException Outcome → Except EVMException Outcome → Prop :=
  fun o1 o2 =>
    (∃ next s1 s2,
      o1 = .ok (.jump next s1) ∧
      o2 = .ok (.jump next s2) ∧
      CheckedPostStepRelMode useOpt program next s1 s2) ∨
    (InteractionCongruence.Block.RuntimeOutcomeRel o1 o2 ∧
      ∀ next s, o1 ≠ .ok (.jump next s))

theorem openStep_checkedPostCleanProgramMode_congr
    {useOpt : Bool} {program : Program} {label : Label}
    {state1 state2 : EVMState}
    (hTypedOut : (checkedPostCleanProgramMode useOpt program).WellTyped)
    (hStep : CheckedPostStepRelMode useOpt program label state1 state2) :
    Simulation.Interaction.Rel (CheckedPostOutcomeRelMode useOpt program)
      (InteractionSemantics.Program.openStep program label state1)
      (InteractionSemantics.Program.openStep
        (checkedPostCleanProgramMode useOpt program) label state2) := by
  cases useOpt with
  | true =>
      simpa [checkedPostCleanProgramMode, CheckedPostOutcomeRelMode, CheckedPostStepRelMode] using
        openStep_checkedPostCleanProgram_congr hTypedOut hStep
  | false =>
      simp only [checkedPostCleanProgramMode, Bool.false_eq_true, ↓reduceIte] at hTypedOut ⊢
      by_cases hCond : (program.wellTyped? && program.programCounterIndependent?) = true
      · rw [if_pos hCond] at hTypedOut ⊢
        have hBoth : program.wellTyped? = true ∧ program.programCounterIndependent? = true := by
          simpa [Bool.and_eq_true] using hCond
        have hPC := Program.programCounterIndependent_of_check hBoth.2
        have hRel : SameRuntimeData state1 state2 := by
          simpa [CheckedPostStepRelMode] using hStep
        refine Simulation.Interaction.Rel.mono
          (InteractionCongruence.Program.openStep_runtimeRel hTypedOut hPC hRel) ?_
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
      · rw [if_neg hCond] at hTypedOut
        exact False.elim (hTypedOut.2.2.1 rfl)

@[irreducible] def fullVirtualBlocksMode (useOpt : Bool) (base : Program) : List Block :=
  (checkedPostCleanProgramMode useOpt
    (VirtualStack.canonProgramMode useOpt
      (canonSinglesProgramMode useOpt
        (MetadataStrip.stripMetadataProgramMode useOpt base)))).blocks

def fullVirtualTransformMode (useOpt : Bool) (base : Program) : Program :=
  { entry := base.entry
    blocks := fullVirtualBlocksMode useOpt base }

@[simp] theorem fullVirtualTransformMode_entry (useOpt : Bool) (base : Program) :
    (fullVirtualTransformMode useOpt base).entry = base.entry := rfl

theorem fullVirtualTransformMode_eq (useOpt : Bool) (base : Program) :
    fullVirtualTransformMode useOpt base =
      checkedPostCleanProgramMode useOpt
        (VirtualStack.canonProgramMode useOpt
          (canonSinglesProgramMode useOpt
            (MetadataStrip.stripMetadataProgramMode useOpt base))) := by
  unfold fullVirtualTransformMode fullVirtualBlocksMode
  have hE :
      (checkedPostCleanProgramMode useOpt
        (VirtualStack.canonProgramMode useOpt
          (canonSinglesProgramMode useOpt
            (MetadataStrip.stripMetadataProgramMode useOpt base)))).entry = base.entry := by
    simp
  cases hP :
    checkedPostCleanProgramMode useOpt
      (VirtualStack.canonProgramMode useOpt
        (canonSinglesProgramMode useOpt
          (MetadataStrip.stripMetadataProgramMode useOpt base)))
  rw [hP] at hE
  subst hE
  rfl

abbrev fullVirtualTransform (base : Program) : Program :=
  fullVirtualTransformMode true base

@[simp] theorem fullVirtualTransform_entry (base : Program) :
    (fullVirtualTransform base).entry = base.entry := rfl

end PostVirtualCleanup
end TypedCfg
end EvmCompiler
