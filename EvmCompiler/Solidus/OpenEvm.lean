import EvmCompiler.Assembly.Semantics
import EvmCompiler.Simulation.Interaction
import EvmYul.EVM.Semantics

/-!
# Running bytes without gas and without a callee

`compile_correct` compares the source with the emitted bytes through this
interpreter. It decodes with the pinned EVM and takes the pinned EVM's own
step, except that a gas or memory-size read, an external call and a create are
questions whose answer comes from outside.

Everything here is frozen. If a contestant could change it, "the source matches
it" and "it matches the EVM" could both hold for bytes that do something else.
-/

namespace EvmCompiler
namespace Solidus
namespace OpenEvm

open Assembly (EVMState EVMException EVMOp Halt HaltKind StepResult Word)
open Simulation (CallKind CreateKind ExternalFrame ExternalKind Interaction OpenWorld
  ResourceQuery)

abbrev Run := Interaction EVMException StepResult

def fail (error : EVMException) : Run := .done (.error error)

def continue_ (state : EVMState) : Run := .done (.ok (.running state))

def haltKind? : EVMOp → Option HaltKind
  | .STOP => some .stop
  | .RETURN => some .return
  | .REVERT => some .revert
  | .SELFDESTRUCT => some .selfdestruct
  | _ => none

/-- Instructions that change the world, which a static call forbids. -/
def writes : EVMOp → Bool
  | .SSTORE | .TSTORE | .LOG0 | .LOG1 | .LOG2 | .LOG3 | .LOG4 | .SELFDESTRUCT => true
  | _ => false

/-- The pinned EVM's own step, for an instruction that asks nothing. -/
def closedStep (op : EVMOp) (arg : Option (Word × Nat)) (state : EVMState) : Run :=
  if writes op && !state.executionEnv.perm then
    fail .StaticModeViolation
  else
    match EvmYul.step op arg state with
    | .error error => fail error
    | .ok next =>
        match haltKind? op with
        | none => continue_ next
        | some kind =>
            .done (.ok (.halted
              { kind := kind, state := next, output := kind.output next }))

def resourceStep (query : ResourceQuery) (state : EVMState) : Run :=
  .request (.resource query) fun value =>
    continue_ (state.replaceStackAndIncrPC (state.stack.push value))

/-- The caller resumes with the reply's world, return data and status word. -/
def resume (state : EVMState) (rest : EvmYul.Stack Word) (world : OpenWorld)
    (machine : EvmYul.MachineState) (word : Word) : Run :=
  continue_ (EvmYul.EVM.State.incrPC
    { state with
      toSharedState :=
        { OpenWorld.installEVMShared state.toSharedState world with
          toMachineState := machine }
      stack := word :: rest })

def callStep (kind : CallKind) (state : EVMState) : Run :=
  match kind.evmOperands? state.stack with
  | none => fail .StackUnderflow
  | some (rest, operands) =>
      let frame := ExternalFrame.ofShared state.toSharedState
      if kind.allowedIn frame operands then
        .request
          (.external (OpenWorld.ofEVMShared state.toSharedState)
            (.call (frame.callRequest kind operands)))
          fun reply =>
            resume state rest reply.postWorld
              (operands.callLocal.finishMachine state.toMachineState reply.returnData)
              reply.statusWord
      else
        fail .StaticModeViolation

def createStep (kind : CreateKind) (state : EVMState) : Run :=
  match kind.evmOperands? state.stack with
  | none => fail .StackUnderflow
  | some (rest, operands) =>
      let frame := ExternalFrame.ofShared state.toSharedState
      if frame.permission then
        .request
          (.external (OpenWorld.ofEVMShared state.toSharedState)
            (.create (frame.createRequest kind operands)))
          fun reply =>
            resume state rest reply.postWorld
              (operands.createLocal.finishMachine state.toMachineState reply.returnData)
              reply.address
      else
        fail .StaticModeViolation

/-- `PUSH0` counts as invalid: the compiler never emits it. -/
def instructionStep (op : EVMOp) (arg : Option (Word × Nat)) (state : EVMState) : Run :=
  match op with
  | .PUSH0 => fail .InvalidInstruction
  | op =>
      match ExternalKind.ofEVMOperation? op with
      | some (.call kind) => callStep kind state
      | some (.create kind) => createStep kind state
      | none =>
          match op with
          | .GAS => resourceStep .gas state
          | .MSIZE => resourceStep .msize state
          | _ => closedStep op arg state

def step (code : ByteArray) (state : EVMState) : Run :=
  match EvmYul.EVM.decode code state.pc with
  | none => fail .InvalidInstruction
  | some (op, arg) => instructionStep op arg state

def run (code : ByteArray) : Nat → EVMState → Run
  | 0, state => continue_ state
  | steps + 1, state =>
      (step code state).bind fun
        | .running next => run code steps next
        | .halted halt => .done (.ok (.halted halt))

end OpenEvm
end Solidus
end EvmCompiler
