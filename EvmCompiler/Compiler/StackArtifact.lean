import EvmCompiler.Functions.StackLowering
import EvmCompiler.Functions.StackPressureNormalizationProgram
import EvmCompiler.Functions.Compiler
import EvmCompiler.Functions.OpenSupportCheck
import EvmCompiler.Locals.Compiler
import EvmCompiler.Structured.SourceAcceptedCheck
import EvmCompiler.Structured.Semantics
import EvmCompiler.Structured.TypedCfgCompiler
import EvmCompiler.TypedCfg.Certificate
import EvmCompiler.TypedCfg.PeepholeSpine
import EvmCompiler.TypedCfg.PeepholeNoopSwapProgram
import EvmCompiler.TypedCfg.PeepholeSeamCancel
import EvmCompiler.TypedCfg.PeepholeSeamCancelEff
import EvmCompiler.TypedCfg.ShuffleCanonChain
import EvmCompiler.TypedCfg.BlockReorderCanon
import EvmCompiler.TypedCfg.ConstTrueBranch
import EvmCompiler.TypedCfg.VirtualStackCanon
import EvmCompiler.TypedCfg.PostVirtualCleanup
import EvmCompiler.Assembly.Bytecode

namespace EvmCompiler
namespace Compiler
namespace StackArtifact

/-!
Compiler-owned artifact for the checked stack-allocation path.

The record retains the actual output of each adjacent compiler pass and the
existing TypedCfg certificate. It contains no memory-allocation policy, spill
plan, or source memory-safety evidence.
-/

structure Artifact where
  normalized : Functions.Program
  locals : Locals.Program
  expressions : Expressions.Program
  entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes
  cfg : TypedCfg.Program
  certified : TypedCfg.Program.CertifiedArtifact
  target : Assembly.TargetProgram
  useOpt : Bool := true

abbrev reorderedProgram (cfg : TypedCfg.Program) : TypedCfg.Program :=
  TypedCfg.ConstTrueBranch.optimizedProgram
    (TypedCfg.ShuffleCanon.chainCanonProgram
      (TypedCfg.Peephole.seamCancelProgramEff
        (TypedCfg.Peephole.peepholeProgram
          (TypedCfg.Peephole.normalizeProgram cfg))))

abbrev virtualProgramMode (useOpt : Bool) (cfg : TypedCfg.Program) : TypedCfg.Program :=
  TypedCfg.PostVirtualCleanup.fullVirtualTransformMode useOpt (reorderedProgram cfg)

abbrev virtualProgram (cfg : TypedCfg.Program) : TypedCfg.Program :=
  virtualProgramMode true cfg

/--
Fail-open gate for the virtual-stack layer, parameterized by `useOpt`
(`true` = full optimization pipeline, `false` = PR #29 baseline pipeline).
-/
def virtualCertifiedModeFrom? (useOpt : Bool) (rp : TypedCfg.Program) :
    Option TypedCfg.Program.CertifiedArtifact := do
  let vp := TypedCfg.PostVirtualCleanup.fullVirtualTransformMode useOpt rp
  let candidate ← vp.compileCertified?
  if vp.programCounterIndependent? then
    pure ()
  else
    none
  if decide
      (TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget vp ≤
        TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget rp) then
    some candidate
  else
    none

def virtualCertifiedMode? (useOpt : Bool) (cfg : TypedCfg.Program) :
    Option TypedCfg.Program.CertifiedArtifact :=
  virtualCertifiedModeFrom? useOpt (reorderedProgram cfg)

abbrev virtualCertified? (cfg : TypedCfg.Program) :
    Option TypedCfg.Program.CertifiedArtifact :=
  virtualCertifiedMode? true cfg

theorem virtualCertifiedMode?_parts
    {useOpt : Bool}
    {cfg : TypedCfg.Program}
    {artifact : TypedCfg.Program.CertifiedArtifact}
    (hChoice : virtualCertifiedMode? useOpt cfg = some artifact) :
    (virtualProgramMode useOpt cfg).compileCertified? = some artifact ∧
      (virtualProgramMode useOpt cfg).ProgramCounterIndependent ∧
      TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
          (virtualProgramMode useOpt cfg) ≤
        TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
          (reorderedProgram cfg) := by
  unfold virtualCertifiedMode? virtualCertifiedModeFrom? at hChoice
  dsimp only at hChoice
  change (do
    let candidate ← (virtualProgramMode useOpt cfg).compileCertified?
    if (virtualProgramMode useOpt cfg).programCounterIndependent? then
      pure ()
    else
      none
    if decide
        (TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
            (virtualProgramMode useOpt cfg) ≤
          TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
            (reorderedProgram cfg)) then
      some candidate
    else
      none) = some artifact at hChoice
  cases hCompile :
      (virtualProgramMode useOpt cfg).compileCertified? with
  | none =>
      simp [hCompile] at hChoice
  | some candidate =>
      simp only [hCompile, Option.bind_some] at hChoice
      by_cases hIndependent :
          (virtualProgramMode useOpt cfg).programCounterIndependent? = true
      · simp only [hIndependent, if_true, pure_bind] at hChoice
        by_cases hFuel :
            decide
                (TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
                    (virtualProgramMode useOpt cfg) ≤
                  TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
                    (reorderedProgram cfg)) =
              true
        · simp only [hFuel, if_true, Option.some.injEq] at hChoice
          simp at hChoice
          subst artifact
          exact
            ⟨rfl,
              TypedCfg.Program.programCounterIndependent_of_check
                hIndependent,
              of_decide_eq_true hFuel⟩
        · have hFuelFalse :
              decide
                  (TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
                      (virtualProgramMode useOpt cfg) ≤
                    TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
                      (reorderedProgram cfg)) =
                false :=
            Bool.eq_false_of_not_eq_true hFuel
          simp [hFuelFalse] at hChoice
      · have hIndependentFalse :
            (virtualProgramMode useOpt cfg).programCounterIndependent? = false :=
          Bool.eq_false_of_not_eq_true hIndependent
        simp [hIndependentFalse] at hChoice

theorem virtualCertified?_parts
    {cfg : TypedCfg.Program}
    {artifact : TypedCfg.Program.CertifiedArtifact}
    (hChoice : virtualCertified? cfg = some artifact) :
    (virtualProgram cfg).compileCertified? = some artifact ∧
      (virtualProgram cfg).ProgramCounterIndependent ∧
      TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
          (virtualProgram cfg) ≤
        TypedCfg.InteractionSemantics.CompiledProgram.fuelBudget
          (reorderedProgram cfg) :=
  virtualCertifiedMode?_parts (useOpt := true) hChoice

/-- The certified artifact chosen for a generated CFG under the chain-canon +
block-reorder + virtual-stack splice (parameterized by `useOpt : Bool`). -/
def CertifiedChoiceMode (useOpt : Bool) (cfg : TypedCfg.Program)
    (certified : TypedCfg.Program.CertifiedArtifact) : Prop :=
  ∃ qc,
    (TypedCfg.Peephole.seamCancelProgramEff
        (TypedCfg.Peephole.peepholeProgram
          (TypedCfg.Peephole.normalizeProgram cfg))).compileCertified? = some qc ∧
      certified =
        ((TypedCfg.ShuffleCanon.chainCanonProgram
          (TypedCfg.Peephole.seamCancelProgramEff
              (TypedCfg.Peephole.peepholeProgram
                (TypedCfg.Peephole.normalizeProgram cfg)))).compileCertified?).elim qc
          (fun cc =>
            ((reorderedProgram cfg).compileCertified?).elim cc
              (fun rc => (virtualCertifiedMode? useOpt cfg).getD rc))

abbrev CertifiedChoice (cfg : TypedCfg.Program)
    (certified : TypedCfg.Program.CertifiedArtifact) : Prop :=
  CertifiedChoiceMode true cfg certified

def compileMode? (useOpt : Bool) (source : Functions.Program) : Option Artifact := do
  if Functions.SourceAcceptedCheck.Program.sourceAccepted? source then
    pure ()
  else
    none
  let normalized := Functions.StackPressureNormalization.Program.normalize source
  if Functions.SourceAcceptedCheck.Program.sourceAccepted? normalized then
    pure ()
  else
    none
  let locals ← Functions.StackLowering.lowerProgram? normalized
  let expressions ← Locals.Program.toExpressions? locals
  if Structured.SourceAcceptedCheck.Program.wf?
      expressions.toStructured then
    pure ()
  else
    none
  let entryShapes : Structured.TypedCfgCompiler.ProcEntryShapes := []
  let generated ←
    Structured.TypedCfgCompiler.artifactWithProcEntryShapes?
      expressions.toStructured entryShapes
  let cfg := generated.cfg
  if cfg.programCounterIndependent? then
    pure ()
  else
    none
  let sc :=
    TypedCfg.Peephole.seamCancelProgramEff
      (TypedCfg.Peephole.peepholeProgram
        (TypedCfg.Peephole.normalizeProgram cfg))
  let qcertified ← sc.compileCertified?
  let ccProg := TypedCfg.ShuffleCanon.chainCanonProgram sc
  let certified :=
    (ccProg.compileCertified?).elim qcertified
      (fun cc =>
        let rp := TypedCfg.ConstTrueBranch.optimizedProgram ccProg
        (rp.compileCertified?).elim cc
          (fun rc => (virtualCertifiedModeFrom? useOpt rp).getD rc))
  let target ← Assembly.compileExecutable? certified.target
  if Assembly.Bytecode.targetFitsDecodeWindow? target then
    if Functions.OpenSupportCheck.Program.openSupported? source then
      if Functions.OpenSupportCheck.Program.openSupported? normalized then
        some { normalized, locals, expressions, entryShapes, cfg, certified, target, useOpt }
      else
        none
    else
      none
  else
    none

def compile? (source : Functions.Program) : Option Artifact :=
  compileMode? true source

theorem compileMode?_useOpt
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (hCompile : compileMode? useOpt source = some artifact) :
    artifact.useOpt = useOpt := by
  unfold compileMode? at hCompile
  by_cases h1 : Functions.SourceAcceptedCheck.Program.sourceAccepted? source = true
  · simp only [h1, if_true, pure_bind] at hCompile
    by_cases h2 :
        Functions.SourceAcceptedCheck.Program.sourceAccepted?
          (Functions.StackPressureNormalization.Program.normalize source) = true
    · simp only [h2, if_true, pure_bind] at hCompile
      cases hL : Functions.StackLowering.lowerProgram?
          (Functions.StackPressureNormalization.Program.normalize source) with
      | none => simp [hL] at hCompile
      | some locals =>
          cases hE : Locals.Program.toExpressions? locals with
          | none => simp [hL, hE] at hCompile
          | some expressions =>
              by_cases hW : Structured.SourceAcceptedCheck.Program.wf? expressions.toStructured = true
              · simp [hL, hE, hW] at hCompile
                cases hG : Structured.TypedCfgCompiler.artifactWithProcEntryShapes? expressions.toStructured [] with
                | none => simp [hG] at hCompile
                | some generated =>
                    simp [hG] at hCompile
                    by_cases hI : generated.cfg.programCounterIndependent? = true
                    · simp [hI] at hCompile
                      cases hQ : (TypedCfg.Peephole.seamCancelProgramEff
                          (TypedCfg.Peephole.peepholeProgram
                            (TypedCfg.Peephole.normalizeProgram generated.cfg))).compileCertified? with
                      | none => simp [hQ] at hCompile
                      | some qc =>
                          simp [hQ] at hCompile
                          set certified :=
                            ((TypedCfg.ShuffleCanon.chainCanonProgram
                              (TypedCfg.Peephole.seamCancelProgramEff
                                (TypedCfg.Peephole.peepholeProgram
                                  (TypedCfg.Peephole.normalizeProgram
                                    generated.cfg)))).compileCertified?).elim qc
                              (fun cc =>
                                ((reorderedProgram generated.cfg).compileCertified?).elim cc
                                  (fun rc =>
                                    (virtualCertifiedMode? useOpt generated.cfg).getD rc))
                          change (do
                            let target ← Assembly.compileExecutable? certified.target
                            if Assembly.Bytecode.targetFitsDecodeWindow? target then
                              if Functions.OpenSupportCheck.Program.openSupported? source then
                                if Functions.OpenSupportCheck.Program.openSupported?
                                    (Functions.StackPressureNormalization.Program.normalize source) then
                                  some { normalized := Functions.StackPressureNormalization.Program.normalize source
                                         locals := locals
                                         expressions := expressions
                                         entryShapes := []
                                         cfg := generated.cfg
                                         certified := certified
                                         target := target
                                         useOpt := useOpt }
                                else none
                              else none
                            else none) = some artifact at hCompile
                          cases hT : Assembly.compileExecutable? certified.target with
                          | none => simp [hT] at hCompile
                          | some target =>
                              simp [hT] at hCompile
                              by_cases hWindow : Assembly.Bytecode.targetFitsDecodeWindow? target = true
                              · by_cases hSupported : Functions.OpenSupportCheck.Program.openSupported? source = true
                                · by_cases hNormSupp :
                                      Functions.OpenSupportCheck.Program.openSupported?
                                        (Functions.StackPressureNormalization.Program.normalize source) = true
                                  · simp [hWindow, hSupported, hNormSupp] at hCompile
                                    cases hCompile; rfl
                                  · simp [hWindow, hSupported, hNormSupp] at hCompile
                                · simp [hWindow, hSupported] at hCompile
                              · simp [hWindow] at hCompile
                    · simp [hI] at hCompile
              · simp [hL, hE, hW] at hCompile
    · simp [h2] at hCompile
  · simp [h1] at hCompile

theorem compileMode?_parts
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (hCompile : compileMode? useOpt source = some artifact) :
    artifact.normalized =
        Functions.StackPressureNormalization.Program.normalize source ∧
      Functions.InteractionSemantics.Program.OpenSupported source ∧
      Functions.InteractionSemantics.Program.OpenSupported
        artifact.normalized ∧
      Functions.StackLowering.lowerProgram? artifact.normalized =
        some artifact.locals ∧
      Locals.Program.toExpressions? artifact.locals =
        some artifact.expressions ∧
      artifact.expressions.toStructured.WF ∧
      artifact.entryShapes = [] ∧
      Structured.TypedCfgCompiler.generateWithProcEntryShapes?
          artifact.expressions.toStructured artifact.entryShapes =
        some artifact.cfg ∧
      artifact.cfg.WellTyped ∧
      artifact.cfg.ProgramCounterIndependent ∧
      CertifiedChoiceMode useOpt artifact.cfg artifact.certified ∧
      Assembly.compileExecutable? artifact.certified.target =
        some artifact.target ∧
      Assembly.Bytecode.TargetFitsDecodeWindow artifact.target ∧
      artifact.normalized.SourceAccepted ∧
      source.SourceAccepted := by
  have hSourceAcceptedCheck :
      Functions.SourceAcceptedCheck.Program.sourceAccepted? source = true := by
    by_contra hNot
    have hFalse :
        Functions.SourceAcceptedCheck.Program.sourceAccepted? source = false :=
      Bool.eq_false_of_not_eq_true hNot
    simp [compileMode?, hFalse] at hCompile
  have hSourceAccepted : source.SourceAccepted :=
    Functions.SourceAcceptedCheck.Program.sourceAccepted_of_check
      hSourceAcceptedCheck
  have hNormalizedAcceptedCheck :
      Functions.SourceAcceptedCheck.Program.sourceAccepted?
          (Functions.StackPressureNormalization.Program.normalize source) =
        true := by
    by_contra hNot
    have hFalse :
        Functions.SourceAcceptedCheck.Program.sourceAccepted?
            (Functions.StackPressureNormalization.Program.normalize source) =
          false := Bool.eq_false_of_not_eq_true hNot
    simp [compileMode?, hSourceAcceptedCheck, hFalse] at hCompile
  have hNormalizedAccepted :
      (Functions.StackPressureNormalization.Program.normalize source).SourceAccepted :=
    Functions.SourceAcceptedCheck.Program.sourceAccepted_of_check
      hNormalizedAcceptedCheck
  unfold compileMode? at hCompile
  simp only [hSourceAcceptedCheck, hNormalizedAcceptedCheck, if_true,
    pure_bind] at hCompile
  cases hLocals : Functions.StackLowering.lowerProgram?
      (Functions.StackPressureNormalization.Program.normalize source) with
  | none => simp [hLocals] at hCompile
  | some locals =>
      cases hExpressions : Locals.Program.toExpressions? locals with
      | none => simp [hLocals, hExpressions] at hCompile
      | some expressions =>
          by_cases hWF :
              Structured.SourceAcceptedCheck.Program.wf?
                  expressions.toStructured = true
          · simp [hLocals, hExpressions, hWF] at hCompile
            cases hGenerated :
                Structured.TypedCfgCompiler.artifactWithProcEntryShapes?
                  expressions.toStructured [] with
            | none => simp [hGenerated] at hCompile
            | some generated =>
                simp [hGenerated] at hCompile
                by_cases hIndependent :
                    generated.cfg.programCounterIndependent? = true
                · simp [hIndependent] at hCompile
                  cases hQCert :
                      (TypedCfg.Peephole.seamCancelProgramEff
                        (TypedCfg.Peephole.peepholeProgram
                          (TypedCfg.Peephole.normalizeProgram
                            generated.cfg))).compileCertified? with
                  | none => simp [hQCert] at hCompile
                  | some qc =>
                      simp [hQCert] at hCompile
                      set certified :=
                        ((TypedCfg.ShuffleCanon.chainCanonProgram
                          (TypedCfg.Peephole.seamCancelProgramEff
                            (TypedCfg.Peephole.peepholeProgram
                              (TypedCfg.Peephole.normalizeProgram
                                generated.cfg)))).compileCertified?).elim qc
                          (fun cc =>
                            ((reorderedProgram generated.cfg).compileCertified?).elim cc
                              (fun rc =>
                                (virtualCertifiedMode? useOpt generated.cfg).getD rc))
                          with hCertifiedDef
                      change (do
                        let target ← Assembly.compileExecutable? certified.target
                        if Assembly.Bytecode.targetFitsDecodeWindow? target then
                          if Functions.OpenSupportCheck.Program.openSupported? source then
                            if Functions.OpenSupportCheck.Program.openSupported?
                                (Functions.StackPressureNormalization.Program.normalize source) then
                              some { normalized := Functions.StackPressureNormalization.Program.normalize source
                                     locals := locals
                                     expressions := expressions
                                     entryShapes := []
                                     cfg := generated.cfg
                                     certified := certified
                                     target := target
                                     useOpt := useOpt }
                            else none
                          else none
                        else none) = some artifact at hCompile
                      cases hTarget :
                          Assembly.compileExecutable? certified.target with
                      | none => simp [hTarget] at hCompile
                      | some target =>
                          simp [hTarget] at hCompile
                          by_cases hWindow :
                              Assembly.Bytecode.targetFitsDecodeWindow?
                                  target = true
                          · by_cases hSupported :
                                Functions.OpenSupportCheck.Program.openSupported?
                                    source = true
                            · by_cases hNormalizedSupported :
                                  Functions.OpenSupportCheck.Program.openSupported?
                                    (Functions.StackPressureNormalization.Program.normalize
                                      source) = true
                              · simp [hWindow, hSupported, hNormalizedSupported]
                                  at hCompile
                                cases hCompile
                                refine
                                  ⟨rfl,
                                    Functions.OpenSupportCheck.Program.openSupported_of_check
                                      hSupported,
                                    Functions.OpenSupportCheck.Program.openSupported_of_check
                                      hNormalizedSupported,
                                    by simpa using hLocals,
                                    by simpa using hExpressions,
                                    Structured.SourceAcceptedCheck.Program.wf_of_check
                                      hWF,
                                    rfl, ?_, ?_, ?_, ⟨qc, hQCert, hCertifiedDef⟩,
                                    hTarget, ?_⟩
                                · exact
                                    Structured.TypedCfgCompiler.artifactWithProcEntryShapes?_generate
                                      hGenerated
                                · exact generated.wellTyped
                                · exact
                                    TypedCfg.Program.programCounterIndependent_of_check
                                      hIndependent
                                · exact
                                    ⟨Assembly.Bytecode.targetFitsDecodeWindow_of_check
                                        hWindow,
                                      hNormalizedAccepted, hSourceAccepted⟩
                              · simp [hWindow, hSupported, hNormalizedSupported]
                                  at hCompile
                            · simp [hWindow, hSupported] at hCompile
                          · simp [hWindow] at hCompile
                · simp [hIndependent] at hCompile
          · simp [hLocals, hExpressions, hWF] at hCompile

theorem compile?_parts
    {source : Functions.Program} {artifact : Artifact}
    (hCompile : compile? source = some artifact) :
    artifact.normalized =
        Functions.StackPressureNormalization.Program.normalize source ∧
      Functions.InteractionSemantics.Program.OpenSupported source ∧
      Functions.InteractionSemantics.Program.OpenSupported
        artifact.normalized ∧
      Functions.StackLowering.lowerProgram? artifact.normalized =
        some artifact.locals ∧
      Locals.Program.toExpressions? artifact.locals =
        some artifact.expressions ∧
      artifact.expressions.toStructured.WF ∧
      artifact.entryShapes = [] ∧
      Structured.TypedCfgCompiler.generateWithProcEntryShapes?
          artifact.expressions.toStructured artifact.entryShapes =
        some artifact.cfg ∧
      artifact.cfg.WellTyped ∧
      artifact.cfg.ProgramCounterIndependent ∧
      CertifiedChoice artifact.cfg artifact.certified ∧
      Assembly.compileExecutable? artifact.certified.target =
        some artifact.target ∧
      Assembly.Bytecode.TargetFitsDecodeWindow artifact.target ∧
      artifact.normalized.SourceAccepted ∧
      source.SourceAccepted :=
  compileMode?_parts (useOpt := true) hCompile

theorem compileMode?_sourceWF
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (hCompile : compileMode? useOpt source = some artifact) :
    artifact.expressions.toStructured.WF :=
  (compileMode?_parts hCompile).2.2.2.2.2.1

theorem compile?_sourceWF
    {source : Functions.Program} {artifact : Artifact}
    (hCompile : compile? source = some artifact) :
    artifact.expressions.toStructured.WF :=
  compileMode?_sourceWF (useOpt := true) hCompile

theorem compileMode?_openSupported
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (hCompile : compileMode? useOpt source = some artifact) :
    Functions.InteractionSemantics.Program.OpenSupported source :=
  (compileMode?_parts hCompile).2.1

theorem compile?_openSupported
    {source : Functions.Program} {artifact : Artifact}
    (hCompile : compile? source = some artifact) :
    Functions.InteractionSemantics.Program.OpenSupported source :=
  compileMode?_openSupported (useOpt := true) hCompile

theorem compileMode?_normalizedOpenSupported
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (hCompile : compileMode? useOpt source = some artifact) :
    Functions.InteractionSemantics.Program.OpenSupported artifact.normalized :=
  (compileMode?_parts hCompile).2.2.1

theorem compile?_normalizedOpenSupported
    {source : Functions.Program} {artifact : Artifact}
    (hCompile : compile? source = some artifact) :
    Functions.InteractionSemantics.Program.OpenSupported artifact.normalized :=
  compileMode?_normalizedOpenSupported (useOpt := true) hCompile

theorem compileMode?_frameSafe
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (_hCompile : compileMode? useOpt source = some artifact) :
    artifact.expressions.toStructured.FrameSafe :=
  Structured.Program.frameSafe artifact.expressions.toStructured

theorem compile?_frameSafe
    {source : Functions.Program} {artifact : Artifact}
    (hCompile : compile? source = some artifact) :
    artifact.expressions.toStructured.FrameSafe :=
  compileMode?_frameSafe (useOpt := true) hCompile

theorem compileMode?_assembly
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (hCompile : compileMode? useOpt source = some artifact) :
    Assembly.compile? artifact.certified.target = some artifact.target := by
  obtain ⟨_hNormalized, _hSupported, _hNormalizedSupported, _hLower,
      _hExpressions, _hSourceWF, _hShapes, _hGenerate, _hWellTyped,
      _hIndependent, _hCertified, hTarget, _hWindow,
      _hNormalizedAccepted, _hSourceAccepted⟩ :=
    compileMode?_parts hCompile
  rw [← Assembly.compileExecutable?_eq_compile?]
  exact hTarget

theorem compile?_assembly
    {source : Functions.Program} {artifact : Artifact}
    (hCompile : compile? source = some artifact) :
    Assembly.compile? artifact.certified.target = some artifact.target :=
  compileMode?_assembly (useOpt := true) hCompile

theorem compileMode?_decodingCorrect
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (hCompile : compileMode? useOpt source = some artifact) :
    Assembly.Bytecode.DecodingCorrect artifact.target
      (Assembly.Bytecode.encodeTarget artifact.target) := by
  have hAssembly := compileMode?_assembly hCompile
  obtain ⟨_hNormalized, _hSupported, _hNormalizedSupported, _hLower,
      _hExpressions, _hSourceWF, _hShapes, _hGenerate, _hWellTyped,
      _hIndependent, _hCertified, _hTarget, hWindow,
      _hNormalizedAccepted, _hSourceAccepted⟩ :=
    compileMode?_parts hCompile
  exact
    { decodes :=
        Assembly.Bytecode.compile_decode_correct hAssembly
          (Assembly.Bytecode.compile_decodeSafety hAssembly hWindow) }

theorem compile?_decodingCorrect
    {source : Functions.Program} {artifact : Artifact}
    (hCompile : compile? source = some artifact) :
    Assembly.Bytecode.DecodingCorrect artifact.target
      (Assembly.Bytecode.encodeTarget artifact.target) :=
  compileMode?_decodingCorrect (useOpt := true) hCompile

theorem compileMode?_sourceAccepted
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (hCompile : compileMode? useOpt source = some artifact) :
    source.SourceAccepted := by
  obtain ⟨_hNormalized, _hSupported, _hNormalizedSupported, _hLower,
      _hExpressions, _hSourceWF, _hShapes, _hGenerate, _hWellTyped,
      _hIndependent, _hCertified, _hTarget, _hWindow,
      _hNormalizedAccepted, hSourceAccepted⟩ := compileMode?_parts hCompile
  exact hSourceAccepted

theorem compile?_sourceAccepted
    {source : Functions.Program} {artifact : Artifact}
    (hCompile : compile? source = some artifact) :
    source.SourceAccepted :=
  compileMode?_sourceAccepted (useOpt := true) hCompile

theorem compileMode?_normalizedSourceAccepted
    {useOpt : Bool} {source : Functions.Program} {artifact : Artifact}
    (hCompile : compileMode? useOpt source = some artifact) :
    artifact.normalized.SourceAccepted := by
  obtain ⟨_hNormalized, _hSupported, _hNormalizedSupported, _hLower,
      _hExpressions, _hSourceWF, _hShapes, _hGenerate, _hWellTyped,
      _hIndependent, _hCertified, _hTarget, _hWindow,
      hNormalizedAccepted, _hSourceAccepted⟩ := compileMode?_parts hCompile
  exact hNormalizedAccepted

theorem compile?_normalizedSourceAccepted
    {source : Functions.Program} {artifact : Artifact}
    (hCompile : compile? source = some artifact) :
    artifact.normalized.SourceAccepted :=
  compileMode?_normalizedSourceAccepted (useOpt := true) hCompile

end StackArtifact
end Compiler
end EvmCompiler
