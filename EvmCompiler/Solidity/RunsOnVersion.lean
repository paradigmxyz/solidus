import EvmCompiler.Solidity.DeployedImage
import EvmCompiler.Yul.GasfulCrown
import EvmCompiler.Solidity.StackHeadroomEndToEnd

/-!
# The emitted code runs on the version the input names

The compiler checks its own instruction list. A run only ever stands on an
instruction of that list or on the `INVALID` after it, so checking the list
covers every run.
-/

namespace EvmCompiler
namespace Solidus

open Assembly Assembly.GasfulBridge
open Yul.SolcValidation (EvmVersion)

theorem checksPass {jumps : Array Word} {state : EVMState}
    (h : EvmYul.EVM.X 1 jumps state = .error .OutOfFuel) :
    XSstoreStipendChecksPass jumps state := by
  have no : ∀ {error : EVMException}, error ≠ .OutOfFuel →
      EvmYul.EVM.X 1 jumps state = .error error → False := by
    intro error hNe hX
    exact hNe (Except.error.inj (hX.symm.trans h))
  have memoryGas := fun c =>
    no (by simp) (x_outOfGas_before_memory_charge (fuel := 0) (validJumps := jumps) c)
  have dynamicGas := fun c =>
    no (by simp) (x_outOfGas_before_dynamic_charge (fuel := 0) (validJumps := jumps)
      memoryGas c)
  have gas : XGasChecksPass state := ⟨memoryGas, dynamicGas⟩
  have opcodeValid := fun c =>
    no (by simp) (x_invalid_instruction_after_gas_checks (fuel := 0)
      (validJumps := jumps) gas c)
  have stack : XOpcodeStackChecksPass state := ⟨gas, opcodeValid, fun c =>
    no (by simp) (x_stack_underflow_after_gas_opcode_check (fuel := 0)
      (validJumps := jumps) gas opcodeValid c)⟩
  have jump : XJumpChecksPass jumps state := ⟨stack,
    fun c => no (by simp) (x_bad_jump_destination_after_stack_check (fuel := 0) stack c),
    fun c => no (by simp) (x_bad_jumpi_destination_after_stack_check (fuel := 0) stack c)⟩
  have access : XMemoryAccessChecksPass jumps state := ⟨jump, fun c =>
    no (by simp) (x_invalid_returndatacopy_after_jump_checks (fuel := 0) jump c)⟩
  have limit : XStackLimitChecksPass jumps state := ⟨access, fun c =>
    no (by simp) (x_stack_overflow_after_memory_access_checks (fuel := 0) access c)⟩
  have static : XStaticChecksPass jumps state := ⟨limit, fun c =>
    no (by simp) (x_static_mode_violation_after_stack_limit_checks (fuel := 0) limit c)⟩
  exact ⟨static, fun c =>
    no (by simp) (x_sstore_stipend_outOfGas_after_static_check (fuel := 0) static c)⟩

theorem frameReachable {jumps : Array Word} {initial state : EVMState}
    (h : Reaches jumps initial state) : FrameReachable jumps initial state := by
  induction h with
  | initial => exact .initial
  | @next state after fuel _ hChecks hGoesOn hStep ih =>
      refine .next ih (checksPass hChecks) hStep ?_
      change OpenEvm.haltKind? (decodedOperationAt state) = none at hGoesOn
      unfold haltOutputAt
      split
      · rename_i hOp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hOp
        rcases hOp with hOp | hOp <;> simp [hOp, OpenEvm.haltKind?] at hGoesOn
      · split
        · rename_i hOp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hOp
          rcases hOp with hOp | hOp <;> simp [hOp, OpenEvm.haltKind?] at hGoesOn
        · rfl

theorem runsOn_of_layout {version : EvmVersion} {program : Compact.Program}
    {code : ByteArray} {initial : EVMState}
    (hHas : Solidity.programHas version program = true)
    (hDecode : Compact.DecodingCorrect program code)
    (hSentinel : Compact.decodeAt code
      (Compact.Program.codeByteLength program.code) (.prim .invalid))
    (hLayout : FrameLayoutInvariant program code
      (EvmYul.EVM.D_J code (EvmYul.UInt256.ofNat 0)) initial) :
    RunsOn version code initial := by
  intro state hReaches
  obtain ⟨hCode, hPoint⟩ := hLayout state (frameReachable hReaches)
  unfold instructionAt
  rw [hCode]
  rcases hPoint with ⟨located, hMem, hPc⟩ | hPc
  · obtain ⟨decoded, hInstr, hBytes⟩ := hDecode.decodes located hMem
    have hOne := List.all_eq_true.mp hHas located hMem
    rw [hInstr] at hOne
    rw [hPc, hBytes]
    exact hOne
  · obtain ⟨decoded, hInstr, hBytes⟩ := hSentinel
    simp only [Compact.Instr.decoded?, Option.some.injEq] at hInstr
    subst hInstr
    rw [hPc, hBytes]
    cases version <;> rfl

end Solidus
end EvmCompiler
