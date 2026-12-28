import EvmCompiler.Solidus.Defs
import EvmCompiler.Solidity.SolidusInstall
import EvmCompiler.Solidity.RawAstTotal
import EvmCompiler.Compiler.SolidusObservable

/-!
# Solidus compiler correctness — the public specification

This file is the public entry point to the proof tower. A reader who trusts

* the pinned `EvmYul` EVM interpreter (`EvmYul.EVM.X` and its jumpdest scan
  `EvmYul.EVM.D_J`),
* the Yul source semantics (`Solidity.RawAst.Raw.SourcePreservation.rawObjectRun`
  over the object decoded from the input JSON),
* the semantic framework (`Simulation.Interaction`, `Simulation.OpenWorld`,
  the gas-free interpreter `Solidus.OpenEvm`, and the outcome relations `Assembly.GasfulBridge.RunRefinesOpenTotal` /
  `Solidus.ObservableDoneRel`), and
* the vocabulary in `EvmCompiler/Solidus/Defs.lean`

needs to read nothing else: every other file in the repository is
implementation detail, free to change, and `compile_correct` below is the
complete claim the compiler makes about its output.

## What `compile_correct` says

If the fail-closed entry `Solidus.compileAt?` produces code from raw solc
Standard JSON input and a value for each immutable, then for ANY gas-charged EVM start state related
(`OpenStateRel` — everything pinned except available gas) to the canonical
installed state `Solidus.installedTarget compiled.bytes baseSource`:

1. the *decoded* source object's independent Yul semantics, run from a source
   state with those bytes installed as the executing contract
   (`installedSource`), forward-refines a gas-free run of the bytes, whatever
   outside calls reply, with the frozen observable done relation
   `ObservableDoneRel`: matching halt kinds, equal code-erased world
   (storage, transient storage, balances, nonces, code), equal observable
   machine data, equal output bytes, and forwarded errors (with the
   guarantee that a structural out-of-fuel error cannot be manufactured);
2. the gas-charged interpreter refines that same run with EVERY escape hatch
   removed (`RunRefinesOpenTotal`): it completes in refinement, halts in an
   exceptional frame the source demanded (provably not out-of-fuel, not
   stack-overflow, not bad-jump-destination), or halts out-of-gas with the
   pinned frame-boundary rollback semantics. Nothing else can happen.

Both hold for every large enough step count (`BytesMatch`). `BytesMatch` also says
that the EVM only reaches instructions that the input's EVM version has.

`compile_correct_creation` is the same claim for the creation frame: the
image with a constructor-argument suffix appended, checked against the
interpreter's own jumpdest scan of the full installed image.

What the object builtins mean in the source is part of the compiler's output,
`compiled.context`, and the theorem concludes that it is right: `ContextPinned`
holds it to the input, the immutable values and the emitted bytes. The proof
chooses nothing there.

`Solidus.compile?` is this entry with every immutable slot blank, which is what
creation code carries. `deployed_image` covers what a constructor deploys:
filling the blank slots with some values gives the code compiled with those
values.

## Honest caveats (each also documented at its definition)

* The source semantics represents `stop`/`return`/`selfdestruct` with one
  exception constructor, so a finished source value pins the halt kind only
  up to that set; the output bytes — which are what distinguishes those
  kinds observably — are pinned exactly (`ObservableDoneRel`).
* Exception identity is not claimed for forwarded errors (all non-revert
  EVM exceptions are observationally identical exceptional halts; reverts
  are pinned by their own constructor) — see `ExceptionRel`.
* A normal source completion is observable as an on-chain STOP: empty
  output, return buffer cleared by the STOP (the source's stale pre-STOP
  buffer scratch is unobservable and excluded from the comparison).
* The claim holds for every step count from some point on. The
  `RunRefinesOpenTotal` outcome excludes out-of-fuel, so the count never binds.
* For a source execution that diverges at every fuel (for a given calldata),
  the `ForwardRel` truncation arm makes the source-refinement conjunct vacuous:
  the theorem then constrains only crash-safety of the target, not its
  behavior. Terminating executions — any input on which the source halts at
  some fuel — receive the full guarantee. This is the standard finite-fuel
  partial-correctness boundary.

## Freeze contract (Solidus Arena)

For the optimization challenge, this file, `EvmCompiler/Solidus/Defs.lean`,
the semantic-framework modules named above, the `EvmYul` pin, and
`lean-toolchain` are FROZEN: CI refuses any submission whose copies differ
from the canonical hashes, and the scoring runner independently re-checks
the hashes from configuration outside the submission's reach. The theorems
must elaborate against the submitted compiler with axioms contained in
`{propext, Classical.choice, Quot.sound}` (checked by `#print axioms` in
CI, which also rules out proof holes and `native_decide`).
-/

namespace EvmCompiler
namespace Solidus

/-- Public correctness theorem for the creation frame: the compiled image
with a constructor-argument suffix appended, against the interpreter's own
jumpdest scan of the full installed image. -/
theorem compile_correct_creation
    {rawJson : String} {selection : Solidity.RawAst.Selection}
    {json : Lean.Json} {selected : Solidity.RawAst.SelectedIr}
    {depth : Nat} {values : Immutables} {compiled : Compiled}
    {sourceFuel : Nat} {baseSource : EvmYul.SharedState .Yul}
    {gasfulInitial : Assembly.EVMState}
    (suffix : List UInt8)
    (hJson : Lean.Json.parse rawJson = .ok json)
    (hSelected : Solidity.RawAst.decodeSelectedIr json selection = .ok selected)
    (hCompile :
      compileAt? (depth + 1) rawJson selection values = some compiled)
    (hInitial :
      Assembly.GasfulBridge.OpenStateRel gasfulInitial
        (installedTarget (compiled.bytes ++ suffix) baseSource)) :
    ContextPinned
        (fun name => compileAt? depth rawJson
          { selection with objectSelector := .named name })
        json selection selected.root values compiled.bytes compiled.context ∧
      BytesMatch selected.evmVersion
        (Solidity.RawAst.Raw.SourcePreservation.rawObjectRun (sourceFuel + 1)
          compiled.context selected.root
          (installedSource (compiled.bytes ++ suffix) baseSource))
        (compiled.bytes ++ suffix) baseSource gasfulInitial := by
  obtain ⟨hImage, pinnedJson, pinnedSelected, hPinnedJson, hPinnedSelected,
      hPinned⟩ := compileAt?_parts hCompile
  obtain rfl : pinnedJson = json :=
    Except.ok.inj (hPinnedJson.symm.trans hJson)
  obtain rfl : pinnedSelected = selected :=
    Except.ok.inj (hPinnedSelected.symm.trans hSelected)
  obtain ⟨artifact, cert, source, hCert, hHas, hBytes, hContext⟩ :=
    compileImage?_context hImage
  refine ⟨hPinned, ?_⟩
  rw [hContext]
  rw [hBytes] at hInitial ⊢
  exact Solidity.RawAst.bytesMatch suffix source hJson hSelected hCert hHas hInitial

/-- Public correctness theorem for the compiled image. See the module
docstring for the full reading. -/
theorem compile_correct
    {rawJson : String} {selection : Solidity.RawAst.Selection}
    {json : Lean.Json} {selected : Solidity.RawAst.SelectedIr}
    {depth : Nat} {values : Immutables} {compiled : Compiled}
    {sourceFuel : Nat} {baseSource : EvmYul.SharedState .Yul}
    {gasfulInitial : Assembly.EVMState}
    (hJson : Lean.Json.parse rawJson = .ok json)
    (hSelected : Solidity.RawAst.decodeSelectedIr json selection = .ok selected)
    (hCompile :
      compileAt? (depth + 1) rawJson selection values = some compiled)
    (hInitial :
      Assembly.GasfulBridge.OpenStateRel gasfulInitial
        (installedTarget compiled.bytes baseSource)) :
    ContextPinned
        (fun name => compileAt? depth rawJson
          { selection with objectSelector := .named name })
        json selection selected.root values compiled.bytes compiled.context ∧
      BytesMatch selected.evmVersion
        (Solidity.RawAst.Raw.SourcePreservation.rawObjectRun (sourceFuel + 1)
          compiled.context selected.root
          (installedSource compiled.bytes baseSource))
        compiled.bytes baseSource gasfulInitial := by
  simpa using compile_correct_creation (sourceFuel := sourceFuel) [] hJson hSelected
    hCompile (by simpa using hInitial)

/-- What a constructor deploys. Filling the slots of the blank image with some
values gives the image compiled with those values, so `compile_correct` for that
image covers the deployed code. The compiler can refuse some values, though not
the `probe` ones; for a refused value this says nothing. -/
theorem deployed_image
    {rawJson : String} {selection : Solidity.RawAst.Selection}
    {depth : Nat}
    {values : Immutables}
    {empty filled : Compiled}
    (hEmpty : compileAt? (depth + 1) rawJson selection blank = some empty)
    (hFilled : compileAt? (depth + 1) rawJson selection values = some filled) :
    filled.bytes = fillSlots values empty :=
  Solidity.compileImage?_fill (compileAt?_parts hEmpty).1
    (compileAt?_parts hFilled).1

/-!
## Unlinked-library public surface (DEFERRED — see `CorrectnessUnlinked.lean`)

The two theorems for the verified unlinked-library pipeline
(`compile_correct_unlinked` / `compile_correct_unlinked_patch`) and the entry
`compileUnlinked?` were DEFERRED from the v1 freeze. They now live in the
non-frozen module `EvmCompiler/CorrectnessUnlinked.lean` (statements) and
`EvmCompiler/Solidity/SolidusUnlinked.lean` (entry + proofs), because their
statements irreducibly reference compiler-pipeline vocabulary
(`toSolcYulOrderedProgram?`, `VerifiedStackObjectArtifact`, the artifact
pipeline) that cannot be frozen without freezing optimizable compiler passes.
This frozen file carries only the two linked-image theorems above.
-/

end Solidus
end EvmCompiler
