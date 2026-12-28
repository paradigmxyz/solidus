import EvmCompiler.Assembly.Semantics
import EvmCompiler.Simulation.OpenWorld
import EvmCompiler.Yul.InteractionSemantics
import EvmCompiler.Yul.Installation
import EvmCompiler.Solidity.RawAstPublic
import EvmCompiler.Solidity.StackHeadroomEndToEnd
import EvmCompiler.Solidus.Pinned
import EvmCompiler.Solidus.Bridge
import EvmCompiler.Solidus.OpenEvm
import EvmCompiler.Solidus.Version
import EvmCompiler.Solidus.SourceRun
import EvmCompiler.Solidity.PinnedCheck
import EvmCompiler.Solidity.DeployedImage

/-!
# Solidus spec vocabulary

Frozen definitions for the public correctness statement. Everything the top
theorem (`Solidus.compile_correct` in `EvmCompiler/Correctness.lean`) says is
said in terms of the definitions in this file plus the pinned `EvmYul`
interpreter and the repository's semantic framework (`Simulation.OpenWorld`,
`Simulation.Interaction`, the Yul interaction semantics, and the open
assembly interpreter). No compiler pass structure appears here.

Two definitions reference the mutable compiler by name (`compile?` wraps the
raw-solc entry point and the fail-closed stack-headroom check). That is the
point of the freeze: the *signature and wrapper* are pinned while the
implementation behind them is free to change.

## The observable outcome relation

`ObservableDoneRel` relates a finished source-side Yul run to a finished
open-bytecode run. One honesty note: the imported Yul semantics represents
`stop`, `return`, and `selfdestruct` with a single exception constructor
(`.YulHalt`), so a finished source value pins the halt kind only up to that
three-element set. What distinguishes those kinds observably — the returned
bytes: empty for `stop`/`selfdestruct`, the return buffer for `return` — is
pinned exactly by the `output` field.
-/

namespace EvmCompiler
namespace Solidus

/-- Compile with the given immutables, and report the context the image was
compiled against. Fail-closed: it succeeds only if the raw-solc pipeline
produces an artifact, the stack-headroom certificate for its code checks, and
the reported context is settled by the input and the image (`ContextPinned`).
`depth` bounds how deeply objects nest; a child object's image is this same
function one level down. -/
def compileAt? : Nat → String → Solidity.RawAst.Selection → Immutables →
    Option Compiled
  | 0, _, _, _ => none
  | depth + 1, rawJson, selection, values => do
      let compiled ← Solidity.compileImage? rawJson selection values
      let json ← (Lean.Json.parse rawJson).toOption
      let selected ←
        (Solidity.RawAst.decodeSelectedIr json selection).toOption
      if contextPinned?
          (fun name => compileAt? depth rawJson
            { selection with objectSelector := .named name })
          json selection selected.root values compiled.bytes
          compiled.context then
        some compiled
      else
        none

/-- Deeper nesting than this is refused. -/
def maxObjectDepth : Nat := 16

/-- The public compilation entry point: the emitted byte image, with every
immutable slot blank. -/
def compile? (rawJson : String) (selection : Solidity.RawAst.Selection) :
    Option (List UInt8) :=
  (compileAt? maxObjectDepth rawJson selection blank).map Compiled.bytes

/- NOTE: the fail-closed *unlinked* entry `compileUnlinked?` — and its two
public correctness theorems — were DEFERRED from the v1 freeze. They now live
in the non-frozen modules `EvmCompiler/Solidity/SolidusUnlinked.lean`
(definition + decomposition proofs) and `EvmCompiler/CorrectnessUnlinked.lean`
(theorem statements). See the header of `CorrectnessUnlinked.lean` for why:
their statements irreducibly reference compiler-pipeline vocabulary that cannot
be frozen without freezing optimizable passes. Only the linked `compile?`
entry above is part of the frozen v1 spec vocabulary. -/

/-- Source exceptions the compiled code forwards through the error channel.
Halt-carrying exceptions (`.Revert`, `.YulHalt`) never take this path — they
are pinned by the `revert`/`halt` constructors of `ObservableDoneRel`. -/
def ForwardedException : EvmYul.Yul.Exception → Prop
  | .OutOfFuel | .InvalidArguments | .InvalidInstruction
  | .InvalidMemoryAccess | .StaticModeViolation => True
  | _ => False

/-- Exception agreement for forwarded errors. On the EVM every non-revert
exception is observationally identical — an exceptional frame halt — so the
spec does not claim the exception's identity survives compilation. Reverts and
explicit halts are separate `ObservableDoneRel` constructors and ARE pinned;
the `error` constructor's `ForwardedException` side condition provably excludes
`.Revert`/`.YulHalt` from this channel, so the exclusion is enforced, not merely
intended. The one semantically meaningful guarantee here is directional: a
structural out-of-fuel error on the compiled side can only arise from source
fuel exhaustion — the compiler cannot manufacture fuel failures. The
charged-run theorem (`RunRefinesOpenTotal`) independently excludes out-of-fuel
there. -/
def ExceptionRel (source : EvmYul.Yul.Exception)
    (target : Assembly.EVMException) : Prop :=
  target = .OutOfFuel → source = .OutOfFuel

/-- Observable agreement between a finished source shared state and a final
EVM state: the code-erased open world (nonces, balances, storage, transient
storage, code images) coincides, and the machine data a caller or later
frame could observe — remaining gas, active memory words, memory contents,
and the return buffer — coincides. The return-data scratch register is
deliberately absent: EVM `STOP` clears it, the imported Yul semantics does
not, and nothing can observe it after the frame ends. -/
structure FinalStateObs (source : EvmYul.SharedState .Yul)
    (target : Assembly.EVMState) : Prop where
  world :
    Simulation.OpenWorld.ofYulShared source =
      Simulation.OpenWorld.ofEVMShared target.toSharedState
  gasAvailable : source.gasAvailable = target.gasAvailable
  activeWords :
    source.toMachineState.activeWords = target.toMachineState.activeWords
  memory : source.toMachineState.memory = target.toMachineState.memory
  returnBuffer :
    source.toMachineState.H_return = target.toMachineState.H_return

/-- Frozen observable done relation between a finished source-side Yul run
and a finished open-bytecode run. Every constructor pins the open world, the
observable machine data, and the produced output. A source run that
completes normally is observable as an on-chain `stop` — empty output, and
the return buffer is cleared by the STOP, so the final-state comparison is
taken with the source's stale pre-STOP buffer scratch cleared (its content
is unobservable; this mirrors the existing returnData-scratch exclusion
rationale in `FinalStateObs`'s docstring). Explicit halts pin the halt kind
(up to the source semantics' `.YulHalt` conflation of
`stop`/`return`/`selfdestruct` — see the module docstring), reverts pin
`revert` exactly, and forwarded errors are mapped by `ExceptionRel`. The
`error` constructor's leading `ForwardedException` side condition provably
excludes revert/halt exceptions from the error channel, so "reverts and halts
are pinned by their own constructors" is enforced by the relation, not merely
intended by convention. -/
inductive ObservableDoneRel :
    Except Yul.InteractionSemantics.Failure Yul.InteractionSemantics.State →
      Assembly.Source.ExecutionOutcome → Prop where
  | regular {shared : EvmYul.SharedState .Yul} {vars : EvmYul.Yul.VarStore}
      {halt : Assembly.Halt} :
      halt.kind = .stop →
      FinalStateObs { shared with H_return := ByteArray.empty } halt.state →
      halt.output = halt.kind.output halt.state →
      ObservableDoneRel (.ok (.Ok shared vars)) (.ok (.halted halt))
  | halt {shared : EvmYul.SharedState .Yul} {vars : EvmYul.Yul.VarStore}
      {value : EvmYul.UInt256}
      {failState : Yul.InteractionSemantics.State}
      {halt : Assembly.Halt} :
      (halt.kind = .stop ∨ halt.kind = .return ∨ halt.kind = .selfdestruct) →
      FinalStateObs shared halt.state →
      halt.output = halt.kind.output halt.state →
      ObservableDoneRel
        (.error { exception := .YulHalt (.Ok shared vars) value
                  state := failState })
        (.ok (.halted halt))
  | revert {shared : EvmYul.SharedState .Yul} {vars : EvmYul.Yul.VarStore}
      {failState : Yul.InteractionSemantics.State}
      {halt : Assembly.Halt} :
      halt.kind = .revert →
      FinalStateObs shared halt.state →
      halt.output = halt.kind.output halt.state →
      ObservableDoneRel
        (.error { exception := .Revert (.Ok shared vars)
                  state := failState })
        (.ok (.halted halt))
  | error {failure : Yul.InteractionSemantics.Failure}
      {exception : Assembly.EVMException} :
      ForwardedException failure.exception →
      ExceptionRel failure.exception exception →
      ObservableDoneRel (.error failure) (.error exception)

/-- The source-side initial state: `base` with the compiled image installed as
the executing contract's code at the frame owner's account, entered with an
empty variable store. The interpreter's state also has room for a Yul tree of
that contract. It holds the empty one: the source runs from the decoded object,
and code introspection reads the bytes. -/
def installedSource (bytes : List UInt8) (base : EvmYul.SharedState .Yul) :
    Yul.InteractionSemantics.State :=
  .Ok
    (Yul.Source.Installation.installContractWithCodeImage default
      (Assembly.Bytecode.ofList bytes) base)
    default

/-- The EVM execution environment of the installed frame: the source frame's
fields with the compiled image as the active code. -/
def installedExecutionEnv (image : ByteArray)
    (env : EvmYul.ExecutionEnv .Yul) : EvmYul.ExecutionEnv .EVM where
  codeOwner := env.codeOwner
  sender := env.sender
  source := env.source
  weiValue := env.weiValue
  calldata := env.calldata
  code := image
  gasPrice := env.gasPrice
  header := env.header
  depth := env.depth
  perm := env.perm
  blobVersionedHashes := env.blobVersionedHashes
  codeBytes := image

/-- The open world of `base` with the compiled image installed as the frame
owner's account code. -/
def installedWorld (image : ByteArray) (base : EvmYul.SharedState .Yul) :
    Simulation.OpenWorld :=
  let world := Simulation.OpenWorld.ofYulShared base
  let owner := base.executionEnv.codeOwner
  let account := (base.accountMap.find? owner).getD default
  { world with
    accounts :=
      world.accounts.insert owner
        { Simulation.OpenAccount.ofYul account with codeBytes := image } }

/-- The canonical target start state for a deployed image `bytes` over the
source world `base`: the installed open world, the installed execution
environment, `base`'s machine state and transaction-level fields, program
counter `0`, and an empty operand stack. The gas-charged initial state of
the public theorem is related to this state by
`Assembly.GasfulBridge.OpenStateRel`, which pins every field except the
available gas. -/
def installedTarget (bytes : List UInt8) (base : EvmYul.SharedState .Yul) :
    Assembly.EVMState :=
  let image := Assembly.Bytecode.ofList bytes
  { toSharedState :=
      Simulation.OpenWorld.installEVMShared
        { toState :=
            { accountMap := default
              σ₀ := base.σ₀
              totalGasUsedInBlock := base.totalGasUsedInBlock
              transactionReceipts := base.transactionReceipts
              substate := base.substate
              executionEnv := installedExecutionEnv image base.executionEnv
              blocks := base.blocks
              genesisBlockHeader := base.genesisBlockHeader
              createdAccounts := base.createdAccounts }
          toMachineState := base.toMachineState }
        (installedWorld image base)
    pc := EvmYul.UInt256.ofNat 0
    stack := []
    execLength := 0 }

/-- What running `bytes` has to do with a source run, for a gas-charged EVM
state `initial` that starts where the source does.

The EVM only reaches instructions that `version` has (`RunsOn`).

The other two parts are about one run of the same bytes by the frozen `OpenEvm`, for
every large enough step count, so the proof cannot use a different run, or a
special count, for each. The source matches that run whatever outside calls
reply. The EVM matches it for the replies it got, unless it runs out of gas. -/
def BytesMatch (version : Yul.SolcValidation.EvmVersion)
    (source : Yul.InteractionSemantics.Open Yul.InteractionSemantics.State)
    (bytes : List UInt8) (base : EvmYul.SharedState .Yul)
    (initial : Assembly.EVMState) : Prop :=
  let code := Assembly.Bytecode.ofList bytes
  RunsOn version code initial ∧
  ∃ enough, ∀ steps, enough ≤ steps →
    Simulation.Interaction.ForwardRel
        Yul.FunctionsInteractionPrimitive.Truncated ObservableDoneRel source
        (OpenEvm.run code steps (installedTarget bytes base)) ∧
      ∃ replies, Assembly.GasfulBridge.RunRefinesOpenTotal
        (EvmYul.EVM.X steps (EvmYul.EVM.D_J code (EvmYul.UInt256.ofNat 0)) initial)
        (OpenEvm.run code steps (installedTarget bytes base)) replies

end Solidus
end EvmCompiler
