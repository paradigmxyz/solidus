import EvmCompiler.Solidity.RawAstEndToEnd
import EvmCompiler.Yul.GasfulCrown
import EvmCompiler.Compiler.SolidusObservable
import EvmCompiler.Solidity.OpenEvmAgrees
import EvmCompiler.Solidity.SolidusInstall
import EvmCompiler.Solidity.RunsOnVersion

/-!
# The source matches the emitted bytes

`evm_refines` runs the EVM on the image, followed by any constructor arguments,
and rules out the three endings that would be the compiler's fault: out of fuel
(the fuel exceeds the gas), stack overflow (the stack-headroom certificate) and a
bad jump destination (the EVM's own scan of the image).

`bytesMatch` joins it with the source side, about one run of the frozen
interpreter `Solidus.OpenEvm`.
-/

namespace EvmCompiler
namespace Solidity
namespace RawAst

/-- The EVM only ever stands on an instruction of the compiled program, or on
the `INVALID` after it. -/
theorem frame_layout
    {object : Frontend.Object} {artifact : Frontend.Program.Artifact}
    {baseSource : EvmYul.SharedState .Yul} {gasfulInitial : Assembly.EVMState}
    (suffix : List UInt8)
    (hObject : object.Assembled artifact)
    (hInitial : Assembly.GasfulBridge.OpenStateRel gasfulInitial
      { (Yul.EndToEnd.initialExpressionsStateWithCodeSuffix artifact suffix baseSource).evm with
          pc := EvmYul.UInt256.ofNat 0 }) :
    Assembly.GasfulBridge.FrameLayoutInvariant artifact.codeArtifact.compact.program
      (Assembly.Bytecode.ofList (artifact.image.bytes ++ suffix))
      (EvmYul.EVM.D_J (Assembly.Bytecode.ofList (artifact.image.bytes ++ suffix))
        (EvmYul.UInt256.ofNat 0)) gasfulInitial :=
  Yul.EndToEnd.verifiedArtifact_frameLayoutInvariant_of_artifactFrameInvariantWithCodeSuffix
    suffix hObject
    (Assembly.GasfulBridge.artifactFrameInvariant_of_step
      (Yul.EndToEnd.verifiedArtifact_initialArtifactFramePointWithCodeSuffix
        suffix hObject hInitial)
      (Yul.EndToEnd.verifiedArtifact_frameStepInvariant_of_ordinaryBoundaryWithCodeSuffix
        suffix hObject
        (Yul.EndToEnd.verifiedArtifact_ordinaryBoundaryInvariantWithCodeSuffix
          suffix hObject
          (EvmYul.EVM.D_J (Assembly.Bytecode.ofList (artifact.image.bytes ++ suffix))
            (EvmYul.UInt256.ofNat 0)))))

theorem evm_refines
    {object : Frontend.Object} {artifact : Frontend.Program.Artifact}
    {cert : Assembly.StackHeadroom.Cert}
    {baseSource : EvmYul.SharedState .Yul} {gasfulInitial : Assembly.EVMState}
    (suffix : List UInt8)
    (hProgramCompile : object.Assembled artifact)
    (hCert : artifact.stackHeadroomCert? = some cert)
    (hInitial : Assembly.GasfulBridge.OpenStateRel gasfulInitial
      { (Yul.EndToEnd.initialExpressionsStateWithCodeSuffix artifact suffix baseSource).evm with
          pc := EvmYul.UInt256.ofNat 0 })
    (fuel : Nat) (hFuel : gasfulInitial.gasAvailable.toNat + 6 ≤ fuel) :
    ∃ transcript, Assembly.GasfulBridge.RunRefinesOpenTotal
      (EvmYul.EVM.X fuel
        (EvmYul.EVM.D_J (Assembly.Bytecode.ofList (artifact.image.bytes ++ suffix))
          (EvmYul.UInt256.ofNat 0)) gasfulInitial)
      (Assembly.Compact.InteractionSemantics.openRunNResult
        (Assembly.Bytecode.ofList (artifact.image.bytes ++ suffix)) fuel
        { (Yul.EndToEnd.initialExpressionsStateWithCodeSuffix artifact suffix baseSource).evm with
          pc := EvmYul.UInt256.ofNat 0 })
      transcript := by
  have hLayout := frame_layout suffix hProgramCompile hInitial
  have hFrameCode :=
    Yul.EndToEnd.verifiedArtifact_frameCodeInvariant_of_layoutWithCodeSuffix
      suffix hProgramCompile hLayout
  obtain ⟨transcript, hGasful⟩ :=
    Assembly.GasfulBridge.runRefinesOpen_recursive hFrameCode
      fuel
      Assembly.GasfulBridge.FrameReachable.initial hInitial
  have hCodeEq :=
    Yul.EndToEnd.verifiedArtifact_initial_code_eqWithCodeSuffix suffix hInitial
  have hPcEq :=
    Yul.EndToEnd.verifiedArtifact_initial_pc_eqWithCodeSuffix suffix hInitial
  have hStackEq :=
    Yul.EndToEnd.verifiedArtifact_initial_stack_eqWithCodeSuffix suffix hInitial
  exact ⟨transcript,
      Assembly.GasfulBridge.runRefinesOpenTotal_of_ne hGasful
        (Assembly.GasfulFuelBound.x_ne_outOfFuel_of_gas_lt_fuel _ _ _ hFuel)
        (Frontend.VerifiedStackObjectArtifact.x_ne_stackOverflow_withCodeSuffix
          suffix
          hProgramCompile hCert hCodeEq hPcEq hStackEq _)
        (Frontend.VerifiedStackObjectArtifact.x_ne_badJumpDestination_withCodeSuffix
          suffix
          hProgramCompile hCodeEq hPcEq _)⟩

/-- The EVM only reaches instructions that the input's version has. -/
theorem runs_on
    {object : Frontend.Object} {artifact : Frontend.Program.Artifact}
    {version : Yul.SolcValidation.EvmVersion}
    {baseSource : EvmYul.SharedState .Yul} {gasfulInitial : Assembly.EVMState}
    (suffix : List UInt8)
    (hObject : object.Assembled artifact)
    (hHas : programHas version artifact.codeArtifact.compact.program = true)
    (hInitial : Assembly.GasfulBridge.OpenStateRel gasfulInitial
      { (Yul.EndToEnd.initialExpressionsStateWithCodeSuffix artifact suffix baseSource).evm with
          pc := EvmYul.UInt256.ofNat 0 }) :
    Solidus.RunsOn version
      (Assembly.Bytecode.ofList (artifact.image.bytes ++ suffix)) gasfulInitial := by
  refine Solidus.runsOn_of_layout hHas (hObject.decodingCorrect_withCodeSuffix suffix) ?_
    (frame_layout suffix hObject hInitial)
  obtain ⟨hCode, _⟩ := id hObject
  obtain ⟨_, _, _, _, _, _, hCompact, _, _⟩ :=
    Frontend.Object.compileVerifiedStackCodeArtifactIn?_parts hCode
  obtain ⟨payload, hImage⟩ := hObject.sentinelImage
  rw [hImage]
  simpa [Frontend.Object.verifiedCodeSentinel, List.append_assoc] using
    Assembly.GasfulBridge.compact_compile_sentinel_decodeAt hCompact (payload ++ suffix)

/-- The source matches the emitted bytes for every large enough step count. -/
theorem bytesMatch
    {rawJson : String} {selection : Selection} {json : Lean.Json}
    {selected : SelectedIr} {artifact : Frontend.Program.Artifact}
    {cert : Assembly.StackHeadroom.Cert} {sourceFuel : Nat}
    {baseSource : EvmYul.SharedState .Yul} {gasfulInitial : Assembly.EVMState}
    (suffix : List UInt8)
    (ctx : Raw.SourcePreservation.ArtifactRawSourceContext rawJson selection artifact)
    (hJson : Lean.Json.parse rawJson = .ok json)
    (hSelected : decodeSelectedIr json selection = .ok selected)
    (hCert : artifact.stackHeadroomCert? = some cert)
    (hHas : programHas ctx.selected.evmVersion
      artifact.codeArtifact.compact.program = true)
    (hInitial : Assembly.GasfulBridge.OpenStateRel gasfulInitial
      (Solidus.installedTarget (artifact.image.bytes ++ suffix) baseSource)) :
    Solidus.BytesMatch selected.evmVersion
      (Raw.SourcePreservation.rawObjectRun (sourceFuel + 1)
        artifact.computed.context selected.root
        (Yul.EndToEnd.installedSourceStateWithCodeSuffix artifact suffix baseSource))
      (artifact.image.bytes ++ suffix) baseSource gasfulInitial := by
  obtain rfl : ctx.json = json := Except.ok.inj (ctx.parse.symm.trans hJson)
  obtain rfl : ctx.selected = selected :=
    Except.ok.inj (ctx.selected_ok.symm.trans hSelected)
  obtain ⟨structuredFuel, _, hForward⟩ :=
    Raw.SourcePreservation.rawSourceInstalledPreservedToRawBytecodeWithCodeSuffix
      (rawFuel := sourceFuel) (baseSource := baseSource) suffix ctx
  rw [ctx.context_eq, ← Solidus.installedTarget_eqWithCodeSuffix artifact suffix baseSource,
    Solidus.OpenEvm.run_eq] at hForward
  rw [Solidus.installedTarget_eqWithCodeSuffix artifact suffix baseSource] at hInitial
  refine ⟨runs_on suffix ctx.assembled hHas hInitial, max _ (gasfulInitial.gasAvailable.toNat + 6), fun steps hSteps =>
    ⟨Solidus.OpenEvm.forward_more
        (hForward.mono fun _ _ hDone =>
          Solidity.Raw.SourcePreservation.RawSourceBytecodePrefixDoneRel.observable hDone)
        (le_trans (Nat.le_max_left _ _) hSteps), ?_⟩⟩
  obtain ⟨replies, hTotal⟩ := evm_refines suffix ctx.assembled hCert hInitial
    steps (le_trans (Nat.le_max_right _ _) hSteps)
  rw [← Solidus.installedTarget_eqWithCodeSuffix artifact suffix baseSource,
    Solidus.OpenEvm.run_eq] at hTotal
  exact ⟨replies, hTotal⟩

end RawAst
end Solidity
end EvmCompiler
