import EvmCompiler.Solidus.OpenEvm
import EvmCompiler.Solidus.Decode

/-!
# Instructions that the target chain has

The input names an EVM version. The pinned EVM has the instructions of every
version, so running the bytes on it does not show that an older chain can. This
file says which version brought each instruction, and which instructions a run of
the pinned EVM reaches.
-/

namespace EvmCompiler
namespace Solidus

open Assembly (EVMState EVMOp Word)
open Yul.SolcValidation (EvmVersion)

/-- The versions in order. -/
def age : EvmVersion → Nat
  | .frontier => 0 | .homestead => 1 | .byzantium => 2 | .constantinople => 3
  | .istanbul => 4 | .london => 5 | .paris => 6 | .shanghai => 7 | .cancun => 8
  | .prague => 9 | .osaka => 10

/-- The first version that has an instruction. -/
def introducedIn : EVMOp → EvmVersion
  | .DELEGATECALL => .homestead
  | .RETURNDATASIZE | .RETURNDATACOPY | .STATICCALL | .REVERT => .byzantium
  | .SHL | .SHR | .SAR | .EXTCODEHASH | .CREATE2 => .constantinople
  | .CHAINID | .SELFBALANCE => .istanbul
  | .BASEFEE => .london
  | .PUSH0 => .shanghai
  | .BLOBHASH | .BLOBBASEFEE | .TLOAD | .TSTORE | .MCOPY => .cancun
  | .CLZ => .osaka
  | _ => .frontier

def hasInstruction (version : EvmVersion) (op : EVMOp) : Bool :=
  decide (age (introducedIn op) ≤ age version)

/-- The instruction that `EVM.X` runs next. Past the end of the code it is `STOP`. -/
def instructionAt (state : EVMState) : EVMOp × Option (Word × Nat) :=
  (EvmYul.EVM.decode state.executionEnv.code state.pc).getD (.STOP, none)

/-- `state` after paying for memory. -/
def paidMemory (state : EVMState) : EVMState :=
  { state with
    gasAvailable := state.gasAvailable -
      .ofNat (EvmYul.EVM.memoryExpansionCost state (instructionAt state).1) }

/-- The states that `EVM.X` passes through in this frame. With one unit of fuel
it runs out of fuel exactly when the instruction passes every check before it. -/
inductive Reaches (jumps : Array Word) (initial : EVMState) : EVMState → Prop where
  | initial : Reaches jumps initial initial
  | next {state after : EVMState} {fuel : Nat} :
      Reaches jumps initial state →
      EvmYul.EVM.X 1 jumps state = .error .OutOfFuel →
      OpenEvm.haltKind? (instructionAt state).1 = none →
      EvmYul.EVM.step fuel
          (EvmYul.EVM.C' (paidMemory state) (instructionAt state).1)
          (some (instructionAt state)) (paidMemory state) = .ok after →
      Reaches jumps initial after

/-- Every instruction this run reaches is one that `version` has. -/
def RunsOn (version : EvmVersion) (code : ByteArray) (initial : EVMState) : Prop :=
  ∀ state,
    Reaches (EvmYul.EVM.D_J code (EvmYul.UInt256.ofNat 0)) initial state →
      hasInstruction version (instructionAt state).1 = true

end Solidus
end EvmCompiler
