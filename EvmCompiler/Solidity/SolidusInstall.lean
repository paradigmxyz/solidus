import EvmCompiler.Solidus.Defs
import EvmCompiler.Yul.EndToEnd
import EvmCompiler.Solidity.RawAstSourcePreservation

/-!
# Solidus installation lemmas

Bridges between the frozen Solidus spec vocabulary
(`EvmCompiler/Solidus/Defs.lean`) and the compiler-side canonical initial
states used by the end-to-end theorems (`EvmCompiler/Yul/EndToEnd.lean`):

* `compileAt?_parts` and `compileImage?_context` turn a successful
  `Solidus.compileAt?` run into the raw-source evidence for its image, a
  checked stack-headroom certificate, and the settled context;
* `installedWorld_eq` shows the AST-free installed open world of the spec
  coincides with the code-erased view of the AST-carrying source install;
* `installedTarget_eq` / `installedTarget_eqWithCodeSuffix` identify the
  spec's canonical target start state with the compiler's canonical
  installed expressions-layer EVM state (pc pinned to `0`);
-/

namespace EvmCompiler
namespace Solidus

/-- The raw-source evidence for code compiled with given immutables. -/
theorem compileImage?_context {rawJson : String}
    {selection : Solidity.RawAst.Selection} {values : Immutables}
    {compiled : Compiled}
    (hCompile :
      Solidity.compileImage? rawJson selection values = some compiled) :
    ∃ artifact cert,
      ∃ ctx : Solidity.RawAst.Raw.SourcePreservation.ArtifactRawSourceContext
        rawJson selection artifact,
        artifact.stackHeadroomCert? = some cert ∧
        Solidity.programHas ctx.selected.evmVersion
          artifact.codeArtifact.compact.program = true ∧
          compiled.bytes = artifact.image.bytes ∧
            compiled.context = artifact.computed.context := by
  obtain ⟨program, linkerSymbols, base, artifact, cert, hProgram, _hLinker,
    hBase, hLinked, hArtifact, hCert, hHas, rfl⟩ :=
    Solidity.compileImage?_parts hCompile
  obtain ⟨ctx⟩ :=
    Solidity.RawAst.Raw.SourcePreservation.ArtifactRawSourceContext.nonempty_of_compile
      hBase
  obtain rfl : ctx.program = program :=
    Option.some.inj (ctx.decode.symm.trans hProgram)
  have hAssembled :=
    (Solidity.Frontend.Object.withImmutables?_parts ctx.assembled hArtifact).1
  obtain ⟨hResolved, hOrdered, _⟩ :=
    Solidity.Frontend.Object.compileVerifiedStackCodeArtifactIn?_parts
      hAssembled.1
  rw [Solidity.RawAst.Raw.Object.elaborate?_evmVersion ctx.raw_elaborates] at hHas
  exact ⟨artifact, cert,
    { ctx with
        context := artifact.computed.context
        assembled := hAssembled
        codeArtifact := hAssembled.1
        resolved := hResolved
        ordered := hOrdered
        sourceContext := rfl
        context_eq := rfl }, hCert, hHas, rfl, rfl⟩

/-- A successful `compileAt?` run gives the raw-source evidence for its image,
a checked stack-headroom certificate, and the condition that settles the
context. -/
theorem compileAt?_parts {depth : Nat} {rawJson : String}
    {selection : Solidity.RawAst.Selection} {values : Immutables}
    {compiled : Compiled}
    (hCompile :
      compileAt? (depth + 1) rawJson selection values = some compiled) :
    Solidity.compileImage? rawJson selection values = some compiled ∧
      ∃ json selected,
        Lean.Json.parse rawJson = .ok json ∧
          Solidity.RawAst.decodeSelectedIr json selection = .ok selected ∧
            ContextPinned
              (fun name => compileAt? depth rawJson
                { selection with objectSelector := .named name })
              json selection selected.root values compiled.bytes
              compiled.context := by
  have ofOption : ∀ {ε α : Type} {e : Except ε α} {a : α},
      e.toOption = some a → e = .ok a := by
    intro ε α e a h
    cases e with
    | error err => simp [Except.toOption] at h
    | ok value => simpa [Except.toOption] using h
  simp only [compileAt?, bind, Option.bind_eq_some_iff] at hCompile
  obtain ⟨image, hImage, json, hJson, selected, hSelected, hChecked⟩ :=
    hCompile
  split at hChecked
  · rename_i hPinned
    obtain rfl := Option.some.inj hChecked
    exact ⟨hImage, json, selected, ofOption hJson, ofOption hSelected,
      contextPinned?_sound hPinned⟩
  · simp at hChecked

/-- The AST-free installed open world of the spec equals the code-erased
open world of the AST-carrying source install: `OpenAccount.ofYul` and
`ExecutionEnvRel.toEVM` never read the installed AST slot. -/
theorem installedWorld_eq (contract : Yul.AstContract) (image : ByteArray)
    (base : EvmYul.SharedState .Yul) :
    Simulation.OpenWorld.ofYulShared
        (Yul.Source.Installation.installContractWithCodeImage contract image
          base) =
      installedWorld image base := by
  simp only [Simulation.OpenWorld.ofYulShared, Simulation.OpenWorld.ofYulState,
    Yul.Source.Installation.installContractWithCodeImage, installedWorld]
  rw [Simulation.OpenWorld.mapVal_insert]
  rfl

/-- The spec's canonical target start state is exactly the compiler's
canonical installed expressions-layer EVM state with pc pinned to `0`. -/
theorem installedTarget_eq
    (artifact : Solidity.Frontend.VerifiedStackObjectArtifact)
    (base : EvmYul.SharedState .Yul) :
    installedTarget artifact.image.bytes base =
      { (Yul.EndToEnd.initialExpressionsState artifact base).evm with
        pc := EvmYul.UInt256.ofNat 0 } := by
  simp only [installedTarget, Yul.EndToEnd.initialExpressionsState,
    Yul.EndToEnd.initialFunctionsState,
    Functions.StackRelation.initialTarget, Structured.RunState.initial,
    Yul.FunctionsInteractionRelation.ScopedStateRel.initialTarget,
    Yul.FunctionsInteractionRelation.ScopedStateRel.installedSourceShared,
    Yul.FunctionsInteractionRelation.SharedRel.toEVM]
  rw [installedWorld_eq]
  rfl

/-- Suffix-tolerant variant of `installedTarget_eq` for creation frames
whose code image carries an appended caller-owned byte suffix. -/
theorem installedTarget_eqWithCodeSuffix
    (artifact : Solidity.Frontend.VerifiedStackObjectArtifact)
    (suffix : List UInt8)
    (base : EvmYul.SharedState .Yul) :
    installedTarget (artifact.image.bytes ++ suffix) base =
      { (Yul.EndToEnd.initialExpressionsStateWithCodeSuffix artifact suffix
          base).evm with
        pc := EvmYul.UInt256.ofNat 0 } := by
  simp only [installedTarget,
    Yul.EndToEnd.initialExpressionsStateWithCodeSuffix,
    Yul.EndToEnd.initialFunctionsStateWithCodeSuffix,
    Functions.StackRelation.initialTarget, Structured.RunState.initial,
    Yul.FunctionsInteractionRelation.ScopedStateRel.initialTarget,
    Yul.FunctionsInteractionRelation.ScopedStateRel.installedSourceShared,
    Yul.FunctionsInteractionRelation.SharedRel.toEVM]
  rw [installedWorld_eq]
  rfl

end Solidus
end EvmCompiler
