import EvmCompiler.TypedCfg.VirtualStackPairPreservation
import EvmCompiler.TypedCfg.PostVirtualCleanup
import EvmCompiler.TypedCfg.ShuffleCanonChainCombined
import EvmCompiler.TypedCfg.BlockReorderCanon
import EvmCompiler.TypedCfg.ConstTrueBranch

/-!
# Source-threaded composition for virtual-stack canonicalisation

This module composes the existing source-to-chain proof with the pure block
reorder and the certified two-block virtual-stack scheduler.  The scheduler is
allowed to fire only on a block that still contains a runtime event.  A
chain-canonicalised head or consumed block contains only shuffles/metadata, so
that guard also supplies the runtime stack-realisation fact required by the
pair proof.
-/

namespace EvmCompiler
namespace TypedCfg
namespace Peephole

open Assembly (EVMState SameRuntimeData)
open InteractionCongruence

variable {useOpt : Bool}

abbrev virtualBase (cfg : Program) : Program :=
  ConstTrueBranch.optimizedProgram
    (ShuffleCanon.chainCanonProgram (preChainProgram cfg))

abbrev virtualStripped (useOpt : Bool) (cfg : Program) : Program :=
  MetadataStrip.stripMetadataProgramMode useOpt (virtualBase cfg)

abbrev virtualSingles (useOpt : Bool) (cfg : Program) : Program :=
  PostVirtualCleanup.canonSinglesProgramMode useOpt (virtualStripped useOpt cfg)

abbrev virtualProgram (useOpt : Bool) (cfg : Program) : Program :=
  PostVirtualCleanup.fullVirtualTransformMode useOpt (virtualBase cfg)

@[simp] theorem virtualBase_entry (cfg : Program) :
    (virtualBase cfg).entry = cfg.entry := by
  simp [virtualBase, ConstTrueBranch.optimizedProgram,
    preChainProgram]

@[simp] theorem virtualSingles_entry (useOpt : Bool) (cfg : Program) :
    (virtualSingles useOpt cfg).entry = cfg.entry := by
  simp [virtualSingles]

@[simp] theorem virtualProgram_entry (useOpt : Bool) (cfg : Program) :
    (virtualProgram useOpt cfg).entry = cfg.entry := by
  simp [virtualProgram]

theorem VirtualStack.hasRuntimeEvent_eq_false_of_chainInstr
    {block : Block}
    (hChain : ∀ instr ∈ block.body, ChainInstr instr) :
    VirtualStack.hasRuntimeEvent block = false := by
  unfold VirtualStack.hasRuntimeEvent
  rw [List.any_eq_false]
  intro instr hInstr
  have h := hChain instr hInstr
  cases instr <;> simp [ChainInstr] at h ⊢

theorem VirtualStack.hasRuntimeEvent_chainHead_false
    {program : Program} (hUnique : program.LabelsUnique)
    {block : Block} (hBlock : block ∈ program.blocks)
    {body : List Instr} {out : Shape}
    (hLookup :
      (ShuffleCanon.editTable program).lookup block.label =
        some (.head body out)) :
    VirtualStack.hasRuntimeEvent
        (ShuffleCanon.applyEdit
          (ShuffleCanon.editTable program) block) =
      false := by
  obtain ⟨next, merged, depths, hDepths, hTerm, hNext,
      hBody, hPositions, hResidual⟩ :=
    (chainResidualSpec hUnique).head hBlock hLookup
  apply VirtualStack.hasRuntimeEvent_eq_false_of_chainInstr
  intro instr hInstr
  rw [ShuffleCanon.applyEdit_body_eq, hLookup, hBody] at hInstr
  exact chainInstr_canonBody _ _ instr hInstr

theorem VirtualStack.hasRuntimeEvent_chainConsumed_false
    {program : Program} {block : Block} {out : Shape}
    (hLookup :
      (ShuffleCanon.editTable program).lookup block.label =
        some (.consumed out)) :
    VirtualStack.hasRuntimeEvent
        (ShuffleCanon.applyEdit
          (ShuffleCanon.editTable program) block) =
      false := by
  unfold VirtualStack.hasRuntimeEvent
  rw [ShuffleCanon.applyEdit_body_eq, hLookup]
  rfl

theorem VirtualStack.hasRuntimeEvent_constTrueBlock_false
    {block : Block}
    (hFalse : VirtualStack.hasRuntimeEvent block = false) :
    VirtualStack.hasRuntimeEvent
        (ConstTrueBranch.constTrueBlock block) = false := by
  unfold ConstTrueBranch.constTrueBlock
  split
  next value target fallthrough hLast hTerm =>
    split
    next hValue =>
      unfold VirtualStack.hasRuntimeEvent at hFalse ⊢
      rw [List.any_eq_false] at hFalse ⊢
      intro instr hInstr
      exact hFalse instr (List.mem_of_mem_dropLast hInstr)
    next => exact hFalse
  next => exact hFalse

/--
A virtual-stack eligible block can only come from a chain block that was left
untouched by chain canonicalisation.  Therefore its entry shape is realised by
the source-threaded chain state.
-/
theorem stackRealizes_virtualEligible_of_chainCombined
    {source : Structured.Program}
    {entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes}
    {cfg : Program}
    (context :
      Structured.TypedCfgPreservation.Program.GeneratedContext
        source entryShapes cfg)
    (hSourceWF : source.WF)
    (hTyped : cfg.WellTyped)
    {label : Label} {sourceState chainState constState : EVMState}
    (hCombined :
      ChainCombinedStepRelEff (source := source) (cfg := cfg)
        context.calls label sourceState chainState)
    (hConst : SameRuntimeData chainState constState)
    {block : Block}
    (hFind :
      (virtualBase cfg).findBlock? label = some block)
    (hEvent :
      VirtualStack.hasRuntimeEvent block = true) :
    StackRealizes block.input constState := by
  let Q := preChainProgram cfg
  let C := ShuffleCanon.chainCanonProgram Q
  let T := ConstTrueBranch.constTrueProgram C
  have hTypedQ : Q.WellTyped :=
    seamCancelProgramEff_wellTyped
      (peepholeProgram_wellTyped
        (normalizeProgram_wellTyped hTyped))
  have hUniqueQ : Q.LabelsUnique := hTypedQ.1
  have hTypedC : C.WellTyped :=
    ShuffleCanon.chainCanonProgram_WellTyped hTypedQ
  have hTypedT : T.WellTyped :=
    ConstTrueBranch.wellTyped_constTrueProgram hTypedC
  have hBlockR : block ∈ (virtualBase cfg).blocks := by
    unfold Program.findBlock? at hFind
    exact List.mem_of_find?_eq_some hFind
  have hUniqueR : (virtualBase cfg).LabelsUnique := by
    exact BlockReorder.reorderProgram_labelsUnique T
  have hBlockLabel : block.label = label := by
    unfold Program.findBlock? at hFind
    have hFound := List.find?_some hFind
    simpa using hFound
  have hBlockT : block ∈ T.blocks := by
    exact BlockReorder.reorderProgram_blocks_mem T hBlockR
  rw [ConstTrueBranch.constTrueProgram_blocks,
    List.mem_map] at hBlockT
  obtain ⟨chainBlock, hBlockC, hConstApplied⟩ := hBlockT
  rw [ShuffleCanon.chainCanonProgram_blocks,
    List.mem_map] at hBlockC
  obtain ⟨original, hOriginal, hChainApplied⟩ := hBlockC
  have hChainBlockLabel : chainBlock.label = label := by
    rw [← ConstTrueBranch.constTrueBlock_label chainBlock,
      hConstApplied]
    exact hBlockLabel
  cases hChainLookup :
      (ShuffleCanon.editTable Q).lookup original.label with
  | none =>
      have hOriginalEq : original = chainBlock := by
        simpa [ShuffleCanon.applyEdit, hChainLookup] using hChainApplied
      obtain ⟨seamState, hSeam, hChain⟩ := hCombined
      have hOriginalLabel : original.label = label := by
        rw [hOriginalEq]
        exact hChainBlockLabel
      have hFindQ : Q.findBlock? label = some original := by
        rw [← hOriginalLabel]
        exact Program.findBlock?_eq_some_of_mem hUniqueQ hOriginal
      have hRealMid :=
        stackRealizes_preChain_of_seamCombined
          context hSourceWF hSeam original hFindQ
      have hState : SameRuntimeData seamState chainState := by
        unfold ChainStepRel at hChain
        rw [← hOriginalLabel, hChainLookup] at hChain
        exact hChain
      have hFinalState : SameRuntimeData seamState constState :=
        SameRuntimeData.trans hState hConst
      unfold StackRealizes at hRealMid ⊢
      rw [← SameRuntimeData.stack_eq hFinalState]
      simpa [hOriginalEq, ← hConstApplied] using hRealMid
  | some edit =>
      cases edit with
      | head body out =>
          have hFalse :=
            VirtualStack.hasRuntimeEvent_chainHead_false
              hUniqueQ hOriginal hChainLookup
          have hConstFalse :=
            VirtualStack.hasRuntimeEvent_constTrueBlock_false hFalse
          rw [hChainApplied, hConstApplied, hEvent] at hConstFalse
          contradiction
      | consumed out =>
          have hFalse :=
            VirtualStack.hasRuntimeEvent_chainConsumed_false
              hChainLookup
          have hConstFalse :=
            VirtualStack.hasRuntimeEvent_constTrueBlock_false hFalse
          rw [hChainApplied, hConstApplied, hEvent] at hConstFalse
          contradiction

/--
Compatibility wrapper for callers that obtain eligibility from a certified
left edit rather than carrying it explicitly.
-/
theorem stackRealizes_virtualLeft_of_chainCombined
    {source : Structured.Program}
    {entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes}
    {cfg : Program}
    (context :
      Structured.TypedCfgPreservation.Program.GeneratedContext
        source entryShapes cfg)
    (hSourceWF : source.WF)
    (hTyped : cfg.WellTyped)
    {label : Label} {sourceState chainState constState : EVMState}
    (hCombined :
      ChainCombinedStepRelEff (source := source) (cfg := cfg)
        context.calls label sourceState chainState)
    (hConst : SameRuntimeData chainState constState)
    {block : Block} {choice : VirtualStack.PairChoice}
    (hFind :
      (virtualBase cfg).findBlock? label = some block)
    (hVirtual :
      (VirtualStack.editTableMode useOpt (virtualBase cfg)).lookup block.label =
        some (.left choice)) :
    StackRealizes block.input constState := by
  have hBlock : block ∈ (virtualBase cfg).blocks := by
    unfold Program.findBlock? at hFind
    exact List.mem_of_find?_eq_some hFind
  have hUnique : (virtualBase cfg).LabelsUnique := by
    let Q := preChainProgram cfg
    let C := ShuffleCanon.chainCanonProgram Q
    let T := ConstTrueBranch.constTrueProgram C
    exact BlockReorder.reorderProgram_labelsUnique T
  obtain ⟨hBlockEq, hValid, _⟩ :=
    VirtualStack.block_eq_sourceLeft_of_lookup
      hUnique hBlock hVirtual
  apply stackRealizes_virtualEligible_of_chainCombined
    context hSourceWF hTyped hCombined hConst hFind
  rw [hBlockEq]
  exact hValid.leftHasEvent

/-- Source-to-virtual invariant carried at every reached block entry. -/
def VirtualCombinedStepRelEff (useOpt : Bool) {source : Structured.Program}
    {cfg : Program}
    (calls : List Structured.TypedCfgCompiler.DispatchSite)
    (label : Label) (sourceState finalState : EVMState) : Prop :=
  ∃ chainState constState singleState virtualState,
    ChainCombinedStepRelEff (source := source) (cfg := cfg)
        calls label sourceState chainState ∧
      SameRuntimeData chainState constState ∧
      SameRuntimeData constState singleState ∧
      VirtualStack.CanonStepRel useOpt
        (virtualSingles useOpt cfg) label singleState virtualState ∧
      PostVirtualCleanup.CheckedPostStepRelMode useOpt
        (VirtualStack.canonProgramMode useOpt (virtualSingles useOpt cfg)) label virtualState finalState

/-- One-step outcome relation for the complete source-to-virtual pipeline. -/
def VirtualCombinedOutcomeRelEff (useOpt : Bool) {source : Structured.Program}
    {cfg : Program}
    (calls : List Structured.TypedCfgCompiler.DispatchSite) :
    Except EVMException Outcome → Except EVMException Outcome → Prop :=
  fun sourceOutcome finalOutcome =>
    (∃ (next : Label) (sourceState finalState : EVMState),
      sourceOutcome = .ok (.jump next sourceState) ∧
        finalOutcome = .ok (.jump next finalState) ∧
        VirtualCombinedStepRelEff useOpt
          (source := source) (cfg := cfg)
          calls next sourceState finalState)
    ∨ (InteractionCongruence.Block.RuntimeOutcomeRel
          sourceOutcome finalOutcome ∧
        ∀ (next : Label) (state : EVMState),
          sourceOutcome ≠ .ok (.jump next state))

theorem virtualCombinedStepRelEff_entry_of_generated
    {source : Structured.Program}
    {entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes}
    {cfg : Program}
    (context :
      Structured.TypedCfgPreservation.Program.GeneratedContext
        source entryShapes cfg)
    {sourceState : Structured.RunState} {cfgState : EVMState}
    (hStateRel :
      Structured.TypedCfgPreservation.StateRel
        sourceState [] cfgState) :
    VirtualCombinedStepRelEff useOpt
      (source := source) (cfg := cfg) context.calls
      cfg.entry cfgState cfgState := by
  refine
    ⟨cfgState, cfgState, cfgState, cfgState,
      chainCombinedStepRelEff_entry_of_generated context hStateRel,
      SameRuntimeData.refl cfgState,
      SameRuntimeData.refl cfgState,
      ?_,
      ?_⟩
  · simpa [virtualSingles, virtualStripped, virtualBase, preChainProgram] using
      VirtualStack.canonStepRel_entry useOpt (virtualSingles useOpt cfg) cfgState
  · simpa [virtualSingles, virtualStripped, virtualBase, preChainProgram] using
      PostVirtualCleanup.checkedPostStepRelMode_entry useOpt
        (VirtualStack.canonProgramMode useOpt (virtualSingles useOpt cfg)) cfgState

theorem stackRealizes_virtualStripped_of_chainCombined
    {source : Structured.Program}
    {entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes}
    {cfg : Program}
    (context :
      Structured.TypedCfgPreservation.Program.GeneratedContext
        source entryShapes cfg)
    (hSourceWF : source.WF)
    (hTyped : cfg.WellTyped)
    {label : Label} {sourceState chainState constState stripState : EVMState}
    (hCombined :
      ChainCombinedStepRelEff (source := source) (cfg := cfg)
        context.calls label sourceState chainState)
    (hConst : SameRuntimeData chainState constState)
    (hStrip : SameRuntimeData constState stripState)
    {block : Block}
    (hFind :
      (virtualStripped useOpt cfg).findBlock? label = some block)
    (hEvent :
      VirtualStack.hasRuntimeEvent block = true) :
    StackRealizes block.input stripState := by
  rw [virtualStripped, MetadataStrip.findBlock?_stripMetadataProgramMode useOpt] at hFind
  cases hFindR : (virtualBase cfg).findBlock? label with
  | none => simp [hFindR] at hFind
  | some blockR =>
      simp only [hFindR, Option.map_some, Option.some.injEq] at hFind
      subst hFind
      have hEvR := MetadataStrip.hasRuntimeEvent_of_stripBlockMode hEvent
      have hRealR := stackRealizes_virtualEligible_of_chainCombined
        context hSourceWF hTyped hCombined hConst hFindR hEvR
      unfold StackRealizes at hRealR ⊢
      rw [MetadataStrip.stripBlockMode_input useOpt, ← SameRuntimeData.stack_eq hStrip]
      exact hRealR

theorem stackRealizes_virtualSingles_of_chainCombined
    {source : Structured.Program}
    {entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes}
    {cfg : Program}
    (context :
      Structured.TypedCfgPreservation.Program.GeneratedContext
        source entryShapes cfg)
    (hSourceWF : source.WF)
    (hTyped : cfg.WellTyped)
    {label : Label} {sourceState chainState constState singleState : EVMState}
    (hCombined :
      ChainCombinedStepRelEff (source := source) (cfg := cfg)
        context.calls label sourceState chainState)
    (hConst : SameRuntimeData chainState constState)
    (hSingle : SameRuntimeData constState singleState)
    {block : Block}
    (hFind :
      (virtualSingles useOpt cfg).findBlock? label = some block)
    (hEvent :
      VirtualStack.hasRuntimeEvent block = true) :
    StackRealizes block.input singleState := by
  rw [virtualSingles, PostVirtualCleanup.findBlock?_canonSinglesProgramMode useOpt] at hFind
  cases hFindU : (virtualStripped useOpt cfg).findBlock? label with
  | none => simp [hFindU] at hFind
  | some blockU =>
      simp only [hFindU, Option.map_some, Option.some.injEq] at hFind
      subst hFind
      have hEvU := PostVirtualCleanup.hasRuntimeEvent_of_canonSingleBlockMode hEvent
      have hRealU := stackRealizes_virtualStripped_of_chainCombined
        context hSourceWF hTyped hCombined hConst hSingle hFindU hEvU
      unfold StackRealizes at hRealU ⊢
      rw [PostVirtualCleanup.canonSingleBlockMode_input useOpt]
      exact hRealU

/-- Exact one-step composition of the chain/reorder pipeline and the certified
virtual-stack pair scheduler. -/
theorem openStep_virtualCombinedEff_congr_of_source
    {source : Structured.Program}
    {entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes}
    {cfg : Program}
    (context :
      Structured.TypedCfgPreservation.Program.GeneratedContext
        source entryShapes cfg)
    (hSourceWF : source.WF)
    (hTyped : cfg.WellTyped)
    (hIndependent : cfg.ProgramCounterIndependent)
    (hVirtualTyped : (virtualProgram useOpt cfg).WellTyped)
    {label : Label} {sourceState finalState : EVMState}
    (hStep :
      VirtualCombinedStepRelEff useOpt
        (source := source) (cfg := cfg)
        context.calls label sourceState finalState) :
    Simulation.Interaction.Rel
      (VirtualCombinedOutcomeRelEff useOpt
        (source := source) (cfg := cfg) context.calls)
      (InteractionSemantics.Program.openStep
        cfg label sourceState)
      (InteractionSemantics.Program.openStep
        (virtualProgram useOpt cfg) label finalState) := by
  obtain
    ⟨chainState, constState, singleState, virtualState,
      hChainStep, hConstState, hSingleState,
      hVirtualStep, hPostState⟩ := hStep
  let Q := preChainProgram cfg
  let C := ShuffleCanon.chainCanonProgram Q
  let T := ConstTrueBranch.constTrueProgram C
  let R := BlockReorder.reorderProgram T
  let U := MetadataStrip.stripMetadataProgramMode useOpt R
  let S := PostVirtualCleanup.canonSinglesProgramMode useOpt U
  have hTypedQ : Q.WellTyped :=
    seamCancelProgramEff_wellTyped
      (peepholeProgram_wellTyped
        (normalizeProgram_wellTyped hTyped))
  have hTypedC : C.WellTyped :=
    ShuffleCanon.chainCanonProgram_WellTyped hTypedQ
  have hTypedT : T.WellTyped :=
    ConstTrueBranch.wellTyped_constTrueProgram hTypedC
  have hTypedR : R.WellTyped :=
    BlockReorder.wellTyped_reorderProgram T hTypedT
  have hTypedU : U.WellTyped :=
    MetadataStrip.stripMetadataProgramMode_wellTyped hTypedR
  have hTypedS : S.WellTyped :=
    PostVirtualCleanup.canonSinglesProgramMode_wellTyped hTypedU
  have hIndependentQ : Q.ProgramCounterIndependent :=
    seamCancelProgramEff_programCounterIndependent
      (combined_programCounterIndependent hIndependent)
  have hIndependentC : C.ProgramCounterIndependent :=
    ShuffleCanon.chainCanonProgram_programCounterIndependent
      hIndependentQ
  have hIndependentT : T.ProgramCounterIndependent :=
    ConstTrueBranch.programCounterIndependent_constTrueProgram
      hIndependentC
  have hIndependentR : R.ProgramCounterIndependent :=
    BlockReorder.programCounterIndependent_reorderProgram
      T hIndependentT
  have hIndependentU : U.ProgramCounterIndependent :=
    MetadataStrip.stripMetadataProgramMode_programCounterIndependent
      hIndependentR
  have hIndependentS : S.ProgramCounterIndependent :=
    PostVirtualCleanup.canonSinglesProgramMode_programCounterIndependent
      hIndependentU
  have hChain :=
    openStep_chainCombinedEff_congr_of_source
      context hSourceWF hTyped hIndependent hChainStep
  have hConst :=
    ConstTrueBranch.openStep_constTrueProgram_congr
      hTypedC hIndependentC hConstState (label := label)
  have hStripRaw :=
    MetadataStrip.openStep_stripMetadataProgramMode_congr
      (useOpt := useOpt) (program := R) (label := label) hTypedR hIndependentR hSingleState
  rw [BlockReorder.openStep_reorderProgram T hTypedT.1] at hStripRaw
  have hSinglesRaw :=
    PostVirtualCleanup.openStep_canonSinglesProgramMode_congr
      (useOpt := useOpt) (program := U) (label := label) hTypedU hIndependentU
      (SameRuntimeData.refl singleState)
      (fun blockU hFindU hEvU =>
        stackRealizes_virtualStripped_of_chainCombined
          context hSourceWF hTyped hChainStep hConstState hSingleState
          (by simpa [virtualStripped, virtualBase, U, R, T, C, Q] using hFindU) hEvU)
  have hConstSingles :
      Simulation.Interaction.Rel InteractionCongruence.Block.RuntimeOutcomeRel
        (InteractionSemantics.Program.openStep C label chainState)
        (InteractionSemantics.Program.openStep S label singleState) := by
    refine Simulation.Interaction.Rel.mono
      (Simulation.Interaction.Rel.trans
        (Simulation.Interaction.Rel.trans hConst hStripRaw)
        hSinglesRaw) ?_
    rintro l r ⟨m2, ⟨m1, ha, hb⟩, hc⟩
    exact runtimeOutcomeRel_trans (runtimeOutcomeRel_trans ha hb) hc
  have hRealizesFirst :
      ∀ block choice,
        S.findBlock? label = some block →
          (VirtualStack.editTableMode useOpt S).lookup block.label =
              some (.left choice) →
            StackRealizes block.input singleState := by
    intro block choice hFind hLookup
    have hBlock : block ∈ S.blocks := by
      unfold Program.findBlock? at hFind
      exact List.mem_of_find?_eq_some hFind
    obtain ⟨hBlockEq, hValid, _hRightBlock⟩ :=
      VirtualStack.block_eq_sourceLeft_of_lookup
        hTypedS.1 hBlock hLookup
    have hEvent :
        VirtualStack.hasRuntimeEvent block = true := by
      rw [hBlockEq]
      simpa [VirtualStack.pairEligible] using
        hValid.leftEligible
    exact stackRealizes_virtualSingles_of_chainCombined
      context hSourceWF hTyped hChainStep hConstState hSingleState
        (by simpa [virtualSingles, virtualStripped, virtualBase, S, U, R, T, C, Q] using hFind)
        hEvent
  have hRealizesSecond :
      ∀ (hMiddleTyped :
          (VirtualStack.canonProgramOnceMode useOpt S).WellTyped)
          middle block choice,
        VirtualStack.PairStepRel useOpt S label singleState middle →
          (VirtualStack.canonProgramOnceMode useOpt S).findBlock? label =
              some block →
            (VirtualStack.editTableMode useOpt
                (VirtualStack.canonProgramOnceMode useOpt S)).lookup
                  block.label =
                some (.left choice) →
              StackRealizes block.input middle := by
    intro hMiddleTyped middle block choice
      hFirstStep hFind hSecondLookup
    apply
      VirtualStack.stackRealizes_canonProgramOnce_of_pairStepRel
        hTypedS.1 hMiddleTyped
    · intro original hOriginalFind hNoRight
      have hOriginalMem : original ∈ S.blocks := by
        unfold Program.findBlock? at hOriginalFind
        exact List.mem_of_find?_eq_some hOriginalFind
      have hBlockMem :
          block ∈ (VirtualStack.canonProgramOnceMode useOpt S).blocks := by
        unfold Program.findBlock? at hFind
        exact List.mem_of_find?_eq_some hFind
      obtain ⟨hBlockEq, hSecondValid, _hSecondRight⟩ :=
        VirtualStack.block_eq_sourceLeft_of_lookup
          hMiddleTyped.1 hBlockMem hSecondLookup
      have hSecondEvent :
          VirtualStack.hasRuntimeEvent block = true := by
        rw [hBlockEq]
        simpa [VirtualStack.pairEligible] using
          hSecondValid.leftEligible
      have hAppliedEq :
          VirtualStack.applyEdit
              (VirtualStack.editTableMode useOpt S) original = block := by
        rw [VirtualStack.findBlock?_canonProgram useOpt,
          hOriginalFind] at hFind
        simpa using hFind
      cases hFirstLookup :
          (VirtualStack.editTableMode useOpt S).lookup original.label with
      | none =>
          have hOriginalEq : original = block := by
            simpa [VirtualStack.applyEdit, hFirstLookup] using
              hAppliedEq
          have hEvent :
              VirtualStack.hasRuntimeEvent original = true := by
            rw [hOriginalEq]
            exact hSecondEvent
          exact stackRealizes_virtualSingles_of_chainCombined
            context hSourceWF hTyped hChainStep hConstState hSingleState
              (by simpa [virtualSingles, virtualStripped, virtualBase, S, U, R, T, C, Q] using
                hOriginalFind)
              hEvent
      | some firstEdit =>
          cases firstEdit with
          | left firstChoice =>
              obtain ⟨hOriginalEq, hFirstValid, _hFirstRight⟩ :=
                VirtualStack.block_eq_sourceLeft_of_lookup
                  hTypedS.1 hOriginalMem hFirstLookup
              have hEvent :
                  VirtualStack.hasRuntimeEvent original = true := by
                rw [hOriginalEq]
                simpa [VirtualStack.pairEligible] using
                  hFirstValid.leftEligible
              exact stackRealizes_virtualSingles_of_chainCombined
                context hSourceWF hTyped hChainStep hConstState hSingleState
                  (by simpa [virtualSingles, virtualStripped, virtualBase, S, U, R, T, C, Q] using
                    hOriginalFind)
                  hEvent
          | right firstChoice =>
              exact absurd hFirstLookup
                (hNoRight firstChoice)
    · exact hFirstStep
    · exact hFind
  have hVirtualTypedUnf :
      (PostVirtualCleanup.checkedPostCleanProgramMode useOpt (VirtualStack.canonProgramMode useOpt S)).WellTyped := by
    rw [virtualProgram, PostVirtualCleanup.fullVirtualTransformMode_eq useOpt] at hVirtualTyped
    simpa [virtualBase, S, U, R, T, C, Q] using hVirtualTyped
  have hTypedM : (VirtualStack.canonProgramMode useOpt S).WellTyped :=
    PostVirtualCleanup.checkedPostCleanProgramMode_wellTyped_first hVirtualTypedUnf
  have hVirtual :=
    VirtualStack.openStep_canonProgram_congr
      (useOpt := useOpt) (program := S) hTypedS.1 hTypedS hTypedM
      hIndependentS hRealizesFirst hRealizesSecond
      (by simpa [virtualSingles, virtualStripped, virtualBase, S, U, R, T, C, Q] using hVirtualStep)
  have hPost :
      Simulation.Interaction.Rel
        (PostVirtualCleanup.CheckedPostOutcomeRelMode useOpt (VirtualStack.canonProgramMode useOpt S))
        (InteractionSemantics.Program.openStep (VirtualStack.canonProgramMode useOpt S) label virtualState)
        (InteractionSemantics.Program.openStep (virtualProgram useOpt cfg) label finalState) := by
    rw [virtualProgram, PostVirtualCleanup.fullVirtualTransformMode_eq useOpt]
    simpa [virtualSingles, virtualStripped, virtualBase, S, U, R, T, C, Q] using
      (PostVirtualCleanup.openStep_checkedPostCleanProgramMode_congr
        (useOpt := useOpt) (program := VirtualStack.canonProgramMode useOpt S) (label := label)
        hVirtualTypedUnf
        (by simpa [virtualSingles, virtualStripped, virtualBase, S, U, R, T, C, Q] using hPostState))
  refine Simulation.Interaction.Rel.mono
    (Simulation.Interaction.Rel.trans
      (Simulation.Interaction.Rel.trans
        (Simulation.Interaction.Rel.trans hChain hConstSingles)
        hVirtual)
      hPost) ?_
  rintro sourceOutcome finalOutcome
    ⟨virtualOutcome,
      ⟨singleOutcome,
        ⟨chainOutcome, hSourceChain, hChainSingle⟩,
        hSingleVirtual⟩,
      hVirtualPost⟩
  rcases hSourceChain with
    hSourceJump | ⟨hSourceRuntime, hSourceNotJump⟩
  · obtain ⟨next, sourceNext, chainNext,
        hSourceEq, hChainEq, hChainNext⟩ :=
      hSourceJump
    rw [hChainEq] at hChainSingle
    cases hChainSingle with
    | ok hSingleRuntime =>
        cases hSingleRuntime with
        | jump _ hSingleNext =>
            rename_i singleNext
            rcases hSingleVirtual with
              hVirtualJump |
                ⟨hVirtualRuntime, hSingleNotJump⟩
            · obtain ⟨next₂, singleNext₂, virtualNext,
                  hSingleEq, hVirtualEq, hVirtualNext⟩ :=
                hVirtualJump
              rw [Except.ok.injEq,
                Outcome.jump.injEq] at hSingleEq
              obtain ⟨hNext, hState⟩ := hSingleEq
              subst next₂
              subst singleNext₂
              rw [hVirtualEq] at hVirtualPost
              rcases hVirtualPost with
                ⟨next₃, virtualNext₂, finalNext, hVEq, hFEq, hPostNext⟩ |
                ⟨_, hNotJumpV⟩
              · rw [Except.ok.injEq, Outcome.jump.injEq] at hVEq
                rcases hVEq with ⟨rfl, rfl⟩
                exact Or.inl
                  ⟨next, sourceNext, finalNext,
                    hSourceEq, hFEq,
                    chainNext, singleNext, singleNext, virtualNext,
                    hChainNext, hSingleNext,
                    SameRuntimeData.refl singleNext,
                    hVirtualNext,
                    by simpa [virtualSingles, virtualStripped, virtualBase, S, U, R, T, C, Q] using hPostNext⟩
              · exact False.elim (hNotJumpV next virtualNext rfl)
            · exact absurd rfl
                (hSingleNotJump next singleNext)
  · have hSourceSingle :=
      runtimeOutcomeRel_trans hSourceRuntime hChainSingle
    rcases hSingleVirtual with
      hVirtualJump | ⟨hVirtualRuntime, _hSingleNotJump⟩
    · obtain ⟨next, singleNext, virtualNext,
          hSingleEq, _hVirtualEq, _hVirtualNext⟩ :=
        hVirtualJump
      exfalso
      cases hSourceSingle with
      | error hError =>
          exact absurd hSingleEq (by simp)
      | ok hRuntime =>
          cases hRuntime with
          | jump label hState =>
              exact hSourceNotJump label _ rfl
          | fallthrough hState =>
              exact absurd hSingleEq (by simp)
          | returnDispatch hState =>
              exact absurd hSingleEq (by simp)
          | halt kind hState =>
              exact absurd hSingleEq (by simp)
          | invalid hState =>
              exact absurd hSingleEq (by simp)
    · have hMidRuntime :
          InteractionCongruence.Block.RuntimeOutcomeRel
            sourceOutcome virtualOutcome := by
        cases hSourceSingle with
        | error hSourceError =>
            cases hVirtualRuntime with
            | error hVirtualError =>
                exact .error (hSourceError.trans hVirtualError)
        | ok hSourceResult =>
            cases hVirtualRuntime with
            | ok hVirtualResult =>
                exact .ok
                  (Outcome.RuntimeRel.trans
                    hSourceResult hVirtualResult)
      rcases hVirtualPost with ⟨next₃, vN, fN, hVEq, _, _⟩ | ⟨hPostRuntime, _⟩
      · exfalso
        rw [hVEq] at hMidRuntime
        cases hMidRuntime with
        | ok hR =>
            cases hR with
            | jump _ _ => exact hSourceNotJump next₃ _ rfl
      · exact Or.inr ⟨runtimeOutcomeRel_trans hMidRuntime hPostRuntime, hSourceNotJump⟩

/-- Fuel-bounded source-to-virtual congruence. -/
theorem openRunN_virtualCombinedEff_congr_of_source
    {source : Structured.Program}
    {entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes}
    {cfg : Program}
    (context :
      Structured.TypedCfgPreservation.Program.GeneratedContext
        source entryShapes cfg)
    (hSourceWF : source.WF)
    (hTyped : cfg.WellTyped)
    (hIndependent : cfg.ProgramCounterIndependent)
    (hVirtualTyped : (virtualProgram useOpt cfg).WellTyped) :
    ∀ (fuel : Nat) (label : Label)
        (sourceState finalState : EVMState),
      VirtualCombinedStepRelEff useOpt
          (source := source) (cfg := cfg)
          context.calls label sourceState finalState →
      Simulation.Interaction.Rel
        (VirtualCombinedOutcomeRelEff useOpt
          (source := source) (cfg := cfg) context.calls)
        (InteractionSemantics.Program.openRunN
          cfg fuel label sourceState)
        (InteractionSemantics.Program.openRunN
          (virtualProgram useOpt cfg) fuel label finalState)
  | 0, label, sourceState, finalState, hStep => by
      simp only [InteractionSemantics.Program.openRunN_zero]
      exact .done
        (Or.inl
          ⟨label, sourceState, finalState,
            rfl, rfl, hStep⟩)
  | fuel + 1, label, sourceState, finalState, hStep => by
      rw [InteractionSemantics.Program.openRunN_succ,
        InteractionSemantics.Program.openRunN_succ]
      have hOne :=
        openStep_virtualCombinedEff_congr_of_source
          context hSourceWF hTyped hIndependent
          hVirtualTyped hStep
      apply Simulation.Interaction.Rel.bind_custom hOne
      intro sourceDone finalDone hOutcome
      rcases hOutcome with hJump | hTerminal
      · obtain ⟨next, sourceNext, finalNext,
          hSource, hFinal, hNext⟩ := hJump
        subst hSource
        subst hFinal
        exact
          openRunN_virtualCombinedEff_congr_of_source
            context hSourceWF hTyped hIndependent
            hVirtualTyped fuel next sourceNext finalNext hNext
      · obtain ⟨hRuntime, hNotJump⟩ := hTerminal
        cases hRuntime with
        | error hError =>
            exact .done
              (Or.inr ⟨.error hError, by simp⟩)
        | ok hResult =>
            cases hResult with
            | jump next hState =>
                exact absurd rfl (hNotJump next _)
            | fallthrough hState =>
                exact .done
                  (Or.inr
                    ⟨.ok (.fallthrough hState), by simp⟩)
            | returnDispatch hState =>
                exact .done
                  (Or.inr
                    ⟨.ok (.returnDispatch hState), by simp⟩)
            | halt kind hState =>
                exact .done
                  (Or.inr
                    ⟨.ok (.halt kind hState), by simp⟩)
            | invalid hState =>
                exact .done
                  (Or.inr
                    ⟨.ok (.invalid hState), by simp⟩)

/-- Canonical finite-prefix source-to-virtual congruence. -/
theorem openRunNPrefix_virtualCombinedEff_congr_of_source
    {source : Structured.Program}
    {entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes}
    {cfg : Program}
    (context :
      Structured.TypedCfgPreservation.Program.GeneratedContext
        source entryShapes cfg)
    (hSourceWF : source.WF)
    (hTyped : cfg.WellTyped)
    (hIndependent : cfg.ProgramCounterIndependent)
    (hVirtualTyped : (virtualProgram useOpt cfg).WellTyped)
    (fuel : Nat) (label : Label)
    (sourceState finalState : EVMState)
    (hStep :
      VirtualCombinedStepRelEff useOpt
        (source := source) (cfg := cfg)
        context.calls label sourceState finalState) :
    Simulation.Interaction.Rel
      InteractionCongruence.Block.RuntimeOutcomeRel
      (InteractionSemantics.Program.openRunNPrefix
        cfg fuel label sourceState)
      (InteractionSemantics.Program.openRunNPrefix
        (virtualProgram useOpt cfg) fuel label finalState) := by
  unfold InteractionSemantics.Program.openRunNPrefix
  have hRun :=
    openRunN_virtualCombinedEff_congr_of_source
      context hSourceWF hTyped hIndependent hVirtualTyped
      fuel label sourceState finalState hStep
  apply Simulation.Interaction.Rel.bind_custom hRun
  intro sourceDone finalDone hOutcome
  rcases hOutcome with hJump | hTerminal
  · obtain ⟨next, sourceNext, finalNext,
      hSource, hFinal, hNext⟩ := hJump
    subst hSource
    subst hFinal
    exact .done (.error rfl)
  · obtain ⟨hRuntime, hNotJump⟩ := hTerminal
    cases hRuntime with
    | error hError =>
        exact .done (.error hError)
    | ok hResult =>
        cases hResult with
        | jump next hState =>
            exact absurd rfl (hNotJump next _)
        | fallthrough hState =>
            exact .done (.error rfl)
        | returnDispatch hState =>
            exact .done (.error rfl)
        | halt kind hState =>
            exact .done (.ok (.halt kind hState))
        | invalid hState =>
            exact .done (.error rfl)

theorem runtimeOutcomeRel_of_virtualCombinedOutcomeRelEff_of_not_jump
    {source : Structured.Program} {cfg : Program}
    {calls : List Structured.TypedCfgCompiler.DispatchSite}
    {sourceOutcome finalOutcome : Except EVMException Outcome}
    (hOutcome :
      VirtualCombinedOutcomeRelEff useOpt
        (source := source) (cfg := cfg)
        calls sourceOutcome finalOutcome)
    (hNotJump :
      ∀ (next : Label) (state : EVMState),
        sourceOutcome ≠ .ok (.jump next state)) :
    InteractionCongruence.Block.RuntimeOutcomeRel
      sourceOutcome finalOutcome := by
  rcases hOutcome with hJump | hTerminal
  · obtain ⟨next, sourceState, finalState,
      hSource, hFinal, hStep⟩ := hJump
    exact absurd hSource (hNotJump next sourceState)
  · exact hTerminal.1

theorem assemblySafeHalted_of_virtualCombinedOutcomeRelEff
    {source : Structured.Program} {cfg : Program}
    {calls : List Structured.TypedCfgCompiler.DispatchSite}
    {sourceOutcome finalOutcome : Except EVMException Outcome}
    (hOutcome :
      VirtualCombinedOutcomeRelEff useOpt
        (source := source) (cfg := cfg)
        calls sourceOutcome finalOutcome)
    (hSafe :
      InteractionSemantics.Program.AssemblySafeHalted sourceOutcome) :
    InteractionSemantics.Program.AssemblySafeHalted finalOutcome :=
  assemblySafeHalted_of_runtimeRel
    (runtimeOutcomeRel_of_virtualCombinedOutcomeRelEff_of_not_jump
      hOutcome (assemblySafeHalted_not_jump hSafe))
    hSafe

theorem runSimulates_of_virtualCombinedOutcomeRelEff_halted
    {source : Structured.Program} {cfg : Program}
    {calls : List Structured.TypedCfgCompiler.DispatchSite}
    {target : Assembly.Program}
    {sourceOutcome finalOutcome :
      Except EVMException Outcome}
    {assemblyOutcome : Assembly.Source.ExecutionOutcome}
    (hOutcome :
      VirtualCombinedOutcomeRelEff useOpt
        (source := source) (cfg := cfg)
        calls sourceOutcome finalOutcome)
    (hSimulates :
      InteractionPreservation.OpenBlock.RunSimulates
        target finalOutcome assemblyOutcome)
    (hSafe :
      InteractionSemantics.Program.AssemblySafeHalted sourceOutcome) :
    InteractionPreservation.OpenBlock.RunSimulates
      target sourceOutcome assemblyOutcome :=
  InteractionPreservation.OpenBlock.runtime_left
    (runtimeOutcomeRel_of_virtualCombinedOutcomeRelEff_of_not_jump
      hOutcome (assemblySafeHalted_not_jump hSafe))
    hSimulates

theorem assemblySafeFinished_of_virtualCombinedOutcomeRelEff
    {source : Structured.Program} {cfg : Program}
    {calls : List Structured.TypedCfgCompiler.DispatchSite}
    {sourceOutcome finalOutcome : Except EVMException Outcome}
    (hOutcome :
      VirtualCombinedOutcomeRelEff useOpt
        (source := source) (cfg := cfg)
        calls sourceOutcome finalOutcome)
    (hSafe :
      InteractionSemantics.Program.AssemblySafeFinished sourceOutcome) :
    InteractionSemantics.Program.AssemblySafeFinished finalOutcome :=
  assemblySafeFinished_of_runtimeRel
    (runtimeOutcomeRel_of_virtualCombinedOutcomeRelEff_of_not_jump
      hOutcome (assemblySafeFinished_not_jump hSafe))
    hSafe

theorem runSimulates_of_virtualCombinedOutcomeRelEff_finished
    {source : Structured.Program} {cfg : Program}
    {calls : List Structured.TypedCfgCompiler.DispatchSite}
    {target : Assembly.Program}
    {sourceOutcome finalOutcome :
      Except EVMException Outcome}
    {assemblyOutcome : Assembly.Source.ExecutionOutcome}
    (hOutcome :
      VirtualCombinedOutcomeRelEff useOpt
        (source := source) (cfg := cfg)
        calls sourceOutcome finalOutcome)
    (hSimulates :
      InteractionPreservation.OpenBlock.RunSimulates
        target finalOutcome assemblyOutcome)
    (hSafe :
      InteractionSemantics.Program.AssemblySafeFinished sourceOutcome) :
    InteractionPreservation.OpenBlock.RunSimulates
      target sourceOutcome assemblyOutcome :=
  InteractionPreservation.OpenBlock.runtime_left
    (runtimeOutcomeRel_of_virtualCombinedOutcomeRelEff_of_not_jump
      hOutcome (assemblySafeFinished_not_jump hSafe))
    hSimulates

end Peephole
end TypedCfg
end EvmCompiler
