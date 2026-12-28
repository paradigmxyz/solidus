import EvmCompiler.Correctness

/-!
# Deploy it, then call it

One theorem for what a developer wants: if the source says that the constructor
deploys a contract, then what the bytes deploy behaves as that contract's source
says, in every later call.

Where a child's code sits is up to the compiler, so the source has no fixed
answer for `dataoffset`. `Deploys` therefore asks about every layout that is
right (`ContextPinned`), and the compiler has no say in it.
-/

namespace EvmCompiler
namespace Solidus

open Solidity.RawAst

abbrev Child := Solidity.Frontend.Name → Immutables → Option Compiled

/-- The compiler, applied to a named object of the same contract. -/
def child? (depth : Nat) (rawJson : String) (selection : Selection) : Child :=
  fun name => compileAt? depth rawJson { selection with objectSelector := .named name }

/-- The EVM's own run of `code`. -/
def evmRun (code : List UInt8) (steps : Nat) (initial : Assembly.EVMState) :=
  EvmYul.EVM.X steps
    (EvmYul.EVM.D_J (Assembly.Bytecode.ofList code) (EvmYul.UInt256.ofNat 0)) initial

/-- In every call, from every chain state and with every amount of gas, `image`
followed by `arguments` does what the selected source object says, under a right
reading of its names. -/
def BehavesAs (depth : Nat) (rawJson : String) (selection : Selection)
    (values : Immutables) (image arguments : List UInt8) : Prop :=
  ∃ json selected context,
    Lean.Json.parse rawJson = .ok json ∧
      decodeSelectedIr json selection = .ok selected ∧
        ContextPinned (child? depth rawJson selection) json selection
          selected.root values image context ∧
          ∀ fuel base initial,
            Assembly.GasfulBridge.OpenStateRel initial
              (installedTarget (image ++ arguments) base) →
            BytesMatch selected.evmVersion
              (Raw.SourcePreservation.rawObjectRun (fuel + 1) context
                selected.root (installedSource (image ++ arguments) base))
              (image ++ arguments) base initial

/-- A finished source run that succeeds and hands back `code`. -/
inductive Returns (code : ByteArray) : Except Yul.InteractionSemantics.Failure
    Yul.InteractionSemantics.State → Prop where
  | intro {shared vars value state} : shared.H_return = code →
      Returns code (.error { exception := .YulHalt (.Ok shared vars) value, state })

/-- A finished source run that undoes everything. -/
inductive Fails : Except Yul.InteractionSemantics.Failure
    Yul.InteractionSemantics.State → Prop where
  | revert {shared vars state} :
      Fails (.error { exception := .Revert (.Ok shared vars), state })
  | error {failure} : ForwardedException failure.exception →
      ¬ Yul.FunctionsInteractionPrimitive.Truncated failure → Fails (.error failure)

/-- `code` is the code of a child, with these values in its immutables. -/
def IsCodeOf (child? : Immutables → Option Compiled) (values : Immutables)
    (code : List UInt8) : Prop :=
  ∃ empty, child? blank = some empty ∧ code = fillSlots values empty

/-- The source of the constructor deploys `name`. Whatever right layout it is
given, and whatever outside calls reply, it hands back the code of `name`, or it
fails. -/
def Deploys (depth : Nat) (rawJson : String) (selection : Selection)
    (name : Solidity.Frontend.Name) (fuel : Nat) (arguments : List UInt8)
    (base : EvmYul.SharedState .Yul) : Prop :=
  ∀ json selected image context,
    Lean.Json.parse rawJson = .ok json →
    decodeSelectedIr json selection = .ok selected →
    ContextPinned (child? depth rawJson selection) json selection selected.root
      blank image context →
    ∀ replies ending,
      Simulation.Interaction.Executes
        (Raw.SourcePreservation.rawObjectRun (fuel + 1) context selected.root
          (installedSource (image ++ arguments) base))
        replies ending →
      (∃ values code, IsCodeOf (child? depth rawJson selection name) values code ∧
        Returns (Assembly.Bytecode.ofList code) ending) ∨ Fails ending

/-! ## What the theorem says about the bytes -/

/-- A halt hands back the return buffer, whichever way it halts. -/
theorem OpenEvm.closedStep_output {op : Assembly.EVMOp}
    {arg : Option (Assembly.Word × Nat)} {state : Assembly.EVMState}
    {replies : Simulation.Interaction.Transcript} {halt : Assembly.Halt}
    (hRun : Simulation.Interaction.Executes (OpenEvm.closedStep op arg state) replies
      (.ok (.halted halt))) :
    halt.output = halt.state.toMachineState.H_return := by
  unfold OpenEvm.closedStep at hRun
  split at hRun
  · cases hRun
  split at hRun
  · cases hRun
  rename_i next hStep
  split at hRun <;> cases hRun
  rename_i hKind
  unfold OpenEvm.haltKind? at hKind
  split at hKind <;> cases hKind <;> try rfl
  · cases hStep; rfl
  · change (match state.stack.pop with
      | some ⟨rest, recipient⟩ =>
          Except.ok (EvmYul.EVM.selfdestructState state recipient rest)
      | _ => .error EvmYul.EVM.ExecutionException.StackUnderflow) = .ok next at hStep
    split at hStep <;> cases hStep
    rfl

theorem OpenEvm.step_output {code : ByteArray} {state : Assembly.EVMState}
    {replies : Simulation.Interaction.Transcript} {halt : Assembly.Halt}
    (hRun : Simulation.Interaction.Executes (OpenEvm.step code state) replies
      (.ok (.halted halt))) :
    halt.output = halt.state.toMachineState.H_return := by
  unfold OpenEvm.step OpenEvm.instructionStep OpenEvm.callStep OpenEvm.createStep at hRun
  dsimp only at hRun
  repeat' split at hRun
  all_goals first
    | exact OpenEvm.closedStep_output hRun
    | cases hRun; done
    | (cases hRun with | request _ h => cases h)

theorem OpenEvm.run_output {code : ByteArray} {steps : Nat} {state : Assembly.EVMState}
    {replies : Simulation.Interaction.Transcript} {halt : Assembly.Halt}
    (hRun : Simulation.Interaction.Executes (OpenEvm.run code steps state) replies
      (.ok (.halted halt))) :
    halt.output = halt.state.toMachineState.H_return := by
  induction steps generalizing state replies with
  | zero => cases hRun
  | succ steps ih =>
      unfold OpenEvm.run at hRun
      rcases Simulation.Interaction.Executes.bind_cases hRun with
        ⟨_, h, _⟩ | ⟨result, _, _, _, hStep, hRest⟩
      · cases h
      · cases result with
        | running next => exact ih hRest
        | halted => cases hRest; exact OpenEvm.step_output hStep

/-- Every run of the bytes that ends comes from a run of the source that ends
alike, or that needed more fuel. -/
theorem source_of_bytes {Error₁ Result₁ Error₂ Result₂ : Type}
    {truncated : Error₁ → Prop}
    {ends : Except Error₁ Result₁ → Except Error₂ Result₂ → Prop}
    {source : Simulation.Interaction Error₁ Result₁}
    {bytes : Simulation.Interaction Error₂ Result₂}
    {replies : Simulation.Interaction.Transcript} {final : Except Error₂ Result₂}
    (hRel : Simulation.Interaction.ForwardRel truncated ends source bytes)
    (hRun : Simulation.Interaction.Executes bytes replies final) :
    ∃ replies' ending, Simulation.Interaction.Executes source replies' ending ∧
      (ends ending final ∨ ∃ error, ending = .error error ∧ truncated error) := by
  induction hRun generalizing source with
  | done =>
      cases hRel with
      | truncated h => exact ⟨_, _, .done _, .inr ⟨_, rfl, h⟩⟩
      | done h => exact ⟨_, _, .done _, .inl h⟩
  | request answer _ ih =>
      cases hRel with
      | truncated h => exact ⟨_, _, .done _, .inr ⟨_, rfl, h⟩⟩
      | request h =>
          obtain ⟨replies', ending, hSource, hEnds⟩ := ih (h answer)
          exact ⟨_, ending, .request answer hSource, hEnds⟩

theorem behavesAs {depth : Nat} {rawJson : String} {selection : Selection}
    {values : Immutables} {compiled : Compiled} (arguments : List UInt8)
    (hCompile : compileAt? (depth + 1) rawJson selection values = some compiled) :
    BehavesAs depth rawJson selection values compiled.bytes arguments := by
  obtain ⟨_, json, selected, hJson, hSelected, hPinned⟩ := compileAt?_parts hCompile
  exact ⟨json, selected, compiled.context, hJson, hSelected, hPinned,
    fun _ _ _ hInitial =>
      (compile_correct_creation arguments hJson hSelected hCompile hInitial).2⟩

/-- Deploy it, then call it. The constructor's bytes do what its source says. If
that source deploys `name`, then any code the EVM gets back is the code of `name`,
and in every later call it does what the source of `name` says. The compiler can
refuse some immutable values; for those, the last step says nothing. -/
theorem deploy_then_call {depth : Nat} {rawJson : String} {selection : Selection}
    {creation : Compiled}
    (hCompile : compileAt? (depth + 2) rawJson selection blank = some creation)
    (arguments : List UInt8) :
    BehavesAs (depth + 1) rawJson selection blank creation.bytes arguments ∧
      ∀ name fuel base initial,
        Deploys (depth + 1) rawJson selection name fuel arguments base →
        Assembly.GasfulBridge.OpenStateRel initial
          (installedTarget (creation.bytes ++ arguments) base) →
        ∃ enough, ∀ steps, enough ≤ steps → ∀ final returned,
          evmRun (creation.bytes ++ arguments) steps initial =
              .ok (.success final returned) →
          ∃ values code, returned = Assembly.Bytecode.ofList code ∧
            IsCodeOf (child? (depth + 1) rawJson selection name) values code ∧
            ((child? (depth + 1) rawJson selection name values).isSome →
              BehavesAs depth rawJson
                { selection with objectSelector := .named name } values code []) := by
  refine ⟨behavesAs arguments hCompile, ?_⟩
  intro name fuel base initial hDeploys hInitial
  obtain ⟨_, json, selected, hJson, hSelected, hPinned⟩ := compileAt?_parts hCompile
  obtain ⟨_, enough, hMatch⟩ :=
    (compile_correct_creation (sourceFuel := fuel) arguments hJson hSelected hCompile
      hInitial).2
  refine ⟨enough, fun steps hSteps final returned hRun => ?_⟩
  obtain ⟨hSource, replies, hEvm⟩ := hMatch steps hSteps
  unfold evmRun at hRun
  rw [hRun] at hEvm
  cases hEvm with
  | exceptionalFrame _ _ _ _ h _ => cases h
  | outOfGas h _ => cases h.halted
  | completed hExec hDone =>
    cases hDone with
    | success hSame hKind =>
      obtain ⟨replies', ending, hSourceRun, hEnds⟩ := source_of_bytes hSource hExec
      have hOutput := OpenEvm.run_output hExec
      rcases hDeploys json selected creation.bytes creation.context hJson hSelected
          hPinned replies' ending hSourceRun with ⟨values, code, hCode, hReturns⟩ | hFails
      · refine ⟨values, code, ?_, hCode, ?_⟩
        · cases hReturns with
          | intro hBuffer =>
            rcases hEnds with hEnds | ⟨_, h, hTruncated⟩
            · cases hEnds with
              | halt _ hObs _ => exact hOutput.trans (hObs.returnBuffer.symm.trans hBuffer)
            · cases h; exact hTruncated.elim
        · intro hAccepted
          obtain ⟨app, hApp⟩ := Option.isSome_iff_exists.mp hAccepted
          obtain ⟨empty, hEmpty, rfl⟩ := hCode
          rw [← deployed_image hEmpty hApp]
          exact behavesAs [] hApp
      · exfalso
        cases hFails with
        | revert =>
          rcases hEnds with hEnds | ⟨_, h, hTruncated⟩
          · cases hEnds with
            | revert h => exact hKind h
          · cases h; exact hTruncated.elim
        | error _ hNot =>
          rcases hEnds with hEnds | ⟨_, h, hTruncated⟩
          · cases hEnds with
            | halt => simp_all [ForwardedException]
            | revert => simp_all [ForwardedException]
          · cases h; exact hNot hTruncated

end Solidus
end EvmCompiler
