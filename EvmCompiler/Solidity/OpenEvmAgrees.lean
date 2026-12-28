import EvmCompiler.Solidus.OpenEvm
import EvmCompiler.Solidus.Defs
import EvmCompiler.Solidus.SourceRun
import EvmCompiler.Assembly.GasfulBridge
/-!
# The frozen interpreter and the one the proofs use

The end-to-end proof is about `Compact.InteractionSemantics.openRunNResult`.
`OpenEvm.run` is the one the public theorem names. They agree on every code,
state and step count, and a run that has ended stays ended when given more steps.
-/

namespace EvmCompiler
namespace Solidus
namespace OpenEvm
open Assembly Assembly.GasfulBridge

theorem closed_step (op : PrimOp) (state : EVMState)
    (hc : op.isExternalCallCreate = false) :
    op.step state =
      if writes op.toEVM && !state.executionEnv.perm then .error .StaticModeViolation
      else EvmYul.step op.toEVM none state := by
  cases op
  case returndatacopy => exact (evm_step_returndatacopy_eq_primStep_run state none).symm
  case pop => exact (evm_step_pop_eq_primStep_run state none).symm
  case mload => exact (evm_step_mload_eq_primStep_run state none).symm
  case log0 | log1 | log2 | log3 | log4 =>
    cases h : state.executionEnv.perm with
    | true =>
        first
        | exact (evm_step_log0_eq_primStep_run state none h).symm
        | exact (evm_step_log1_eq_primStep_run state none h).symm
        | exact (evm_step_log2_eq_primStep_run state none h).symm
        | exact (evm_step_log3_eq_primStep_run state none h).symm
        | exact (evm_step_log4_eq_primStep_run state none h).symm
    | false => simp [writes, PrimOp.toEVM, PrimOp.step, PrimOp.continuingStep?, PrimStep.run, h]
  all_goals first
    | (exfalso; revert hc; decide)
    | rfl
    | (simp only [writes, PrimOp.toEVM, Bool.true_and, Bool.not_eq_true']
       cases h : state.executionEnv.perm <;>
         simp [PrimOp.step, PrimOp.continuingStep?, PrimStep.run, h] <;> rfl)

theorem haltKind_eq (op : PrimOp) : op.haltKind? = haltKind? op.toEVM := by
  cases op <;> rfl

theorem callStep_eq (kind : Simulation.CallKind) (state : EVMState) :
    (InteractionSemantics.PrimOp.callStep kind state).bind
        (fun next => .done (.ok (.running next))) = callStep kind state := by
  unfold InteractionSemantics.PrimOp.callStep callStep
  cases kind.evmOperands? state.stack with
  | none => rfl
  | some => dsimp only; split <;> rfl

theorem createStep_eq (kind : Simulation.CreateKind) (state : EVMState) :
    (InteractionSemantics.PrimOp.createStep kind state).bind
        (fun next => .done (.ok (.running next))) = createStep kind state := by
  unfold InteractionSemantics.PrimOp.createStep createStep
  cases kind.evmOperands? state.stack with
  | none => rfl
  | some => dsimp only; split <;> rfl

theorem prim_eq (op : PrimOp) (state : EVMState) :
    Compact.Instr.openStepResult (.prim op) state =
      match Simulation.ExternalKind.ofEVMOperation? op.toEVM with
      | some (.call kind) => callStep kind state
      | some (.create kind) => createStep kind state
      | none =>
          match op.toEVM with
          | .GAS => resourceStep .gas state
          | .MSIZE => resourceStep .msize state
          | _ => closedStep op.toEVM none state := by
  have closed : op.isExternalCallCreate = false → op ≠ .gas → op ≠ .msize →
      Compact.Instr.openStepResult (.prim op) state = closedStep op.toEVM none state := by
    intro hc hg hm
    have hx : Simulation.ExternalKind.ofEVMOperation? op.toEVM = none := by
      cases op <;> first | rfl | (exfalso; revert hc; decide)
    show Simulation.Interaction.bind
      (InteractionSemantics.PrimOp.openStep op state) _ = _
    rw [InteractionSemantics.PrimOp.openStep_closed hx hg hm, closed_step op state hc]
    unfold closedStep
    split
    · rfl
    · cases EvmYul.step op.toEVM none state with
      | error error => rfl
      | ok next =>
          show (match op.haltKind? with | some kind => _ | none => _) = _
          rw [haltKind_eq]
          cases haltKind? op.toEVM <;> rfl
  cases op
  case gas => rfl
  case msize => rfl
  case call | callcode | delegatecall | staticcall => exact callStep_eq _ state
  case create | create2 => exact createStep_eq _ state
  all_goals exact closed rfl (by decide) (by decide)

theorem toEVM_of_ofEVM {op : EVMOp} {prim : PrimOp}
    (h : PrimOp.ofEVM? op = some prim) : prim.toEVM = op := by
  cases op <;> rename_i kind <;> cases kind <;>
    first
    | exact (Option.some_ne_none _ h.symm).elim
    | (obtain rfl := Option.some.inj h; rfl)

theorem jump_eq (state : EVMState) :
    Compact.Instr.openStepResult .jump state = closedStep .JUMP none state := by
  have h : EvmYul.step (τ := .EVM) .JUMP none state =
      match state.stack.pop with
      | some (stack, dest) => .ok { state with pc := dest, stack := stack }
      | none => .error .StackUnderflow := by
    unfold EvmYul.step
    simp only [Id.run]
    cases h : state.stack.pop <;> rfl
  show Simulation.Interaction.bind
    (InteractionSemantics.Target.openStepInstr .jump state) _ = _
  unfold closedStep InteractionSemantics.Target.openStepInstr Target.stepInstrWith
  rw [h]
  cases state.stack.pop <;> rfl

theorem jumpi_eq (state : EVMState) :
    Compact.Instr.openStepResult .jumpi state = closedStep .JUMPI none state := by
  have h : EvmYul.step (τ := .EVM) .JUMPI none state =
      match state.stack.pop2 with
      | some (stack, dest, cond) =>
          .ok
            { state with
              pc := if cond != EvmYul.UInt256.ofNat 0 then dest
                else state.pc + EvmYul.UInt256.ofNat 1
              stack := stack }
      | none => .error .StackUnderflow := by
    unfold EvmYul.step
    simp only [Id.run]
    cases h : state.stack.pop2 <;> rfl
  show Simulation.Interaction.bind
    (InteractionSemantics.Target.openStepInstr .jumpi state) _ = _
  unfold closedStep InteractionSemantics.Target.openStepInstr Target.stepInstrWith
  rw [h]
  cases state.stack.pop2 <;> rfl

theorem bare_eq (op : EVMOp) (state : EVMState)
    (hArg : EvmYul.EVM.argOnNBytesOfInstr op = 0) :
    (match Compact.Instr.ofDecoded? op none with
      | none => .done (.error .InvalidInstruction)
      | some instr => instr.openStepResult state) = instructionStep op none state := by
  cases h : PrimOp.ofEVM? op with
  | some prim =>
      have hOp := toEVM_of_ofEVM h
      subst hOp
      have hDecoded : Compact.Instr.ofDecoded? prim.toEVM none = some (.prim prim) := by
        cases prim <;> rfl
      rw [hDecoded]
      refine (prim_eq prim state).trans ?_
      cases prim <;> rfl
  | none =>
      cases op <;> rename_i kind <;> cases kind <;>
        first
        | exact (Option.some_ne_none _ h).elim
        | exact absurd hArg (by decide)
        | rfl
        | skip
      · exact jump_eq state
      · exact jumpi_eq state

theorem push_eq (op : EVMOp) (value : Word) (state : EVMState)
    (hArg : EvmYul.EVM.argOnNBytesOfInstr op ≠ 0) :
    (match Compact.Instr.ofDecoded? op
        (some (value, EvmYul.EVM.argOnNBytesOfInstr op)) with
      | none => .done (.error .InvalidInstruction)
      | some instr => instr.openStepResult state) =
      instructionStep op (some (value, EvmYul.EVM.argOnNBytesOfInstr op)) state := by
  cases op <;> rename_i kind <;> cases kind <;>
    first
    | exact absurd rfl hArg
    | rfl

theorem step_eq (code : ByteArray) (state : EVMState) :
    Compact.InteractionSemantics.openStepResult code state = step code state := by
  unfold Compact.InteractionSemantics.openStepResult step EvmYul.EVM.decode
  cases code.get? state.pc.toNat >>= EvmYul.EVM.parseInstr with
  | none => rfl
  | some op =>
      by_cases hArg : EvmYul.EVM.argOnNBytesOfInstr op = 0
      · simpa [hArg] using bare_eq op state hArg
      · simpa [hArg] using push_eq op _ state hArg

theorem run_eq (code : ByteArray) (steps : Nat) (state : EVMState) :
    Compact.InteractionSemantics.openRunNResult code steps state =
      run code steps state := by
  induction steps generalizing state with
  | zero => rfl
  | succ steps ih =>
      rw [Compact.InteractionSemantics.openRunNResult_succ, step_eq]
      show Simulation.Interaction.bind _ _ = Simulation.Interaction.bind _ _
      congr 1
      funext result
      cases result with
      | running next => exact ih next
      | halted halt => rfl

theorem run_add (code : ByteArray) (first second : Nat) (state : EVMState) :
    run code (first + second) state =
      Simulation.Interaction.bind (run code first state) fun
        | .running next => run code second next
        | .halted halt => .done (.ok (.halted halt)) := by
  simp only [← run_eq]
  exact Compact.InteractionSemantics.openRunNResult_add code first second state

/-- The source matches a run that has ended, so it matches a longer one. -/
theorem forward_bind
    {source : Simulation.Interaction Yul.InteractionSemantics.Failure
      Yul.InteractionSemantics.State}
    {target : Run} {next : StepResult → Run}
    (hNext : ∀ halt, next (.halted halt) = .done (.ok (.halted halt)))
    (h : Simulation.Interaction.ForwardRel
      Yul.FunctionsInteractionPrimitive.Truncated ObservableDoneRel source target) :
    Simulation.Interaction.ForwardRel
      Yul.FunctionsInteractionPrimitive.Truncated ObservableDoneRel source
      (Simulation.Interaction.bind target next) := by
  induction h with
  | truncated h => exact .truncated h
  | @done left right h =>
      cases right with
      | error error => exact .done h
      | ok result =>
          cases result with
          | running state => cases h
          | halted halt =>
              show Simulation.Interaction.ForwardRel _ _ _ (next (.halted halt))
              rw [hNext]
              exact .done h
  | request _ ih => exact .request ih

theorem forward_more
    {source : Simulation.Interaction Yul.InteractionSemantics.Failure
      Yul.InteractionSemantics.State}
    {code : ByteArray} {state : EVMState} {enough steps : Nat}
    (h : Simulation.Interaction.ForwardRel
      Yul.FunctionsInteractionPrimitive.Truncated ObservableDoneRel source
      (run code enough state))
    (hSteps : enough ≤ steps) :
    Simulation.Interaction.ForwardRel
      Yul.FunctionsInteractionPrimitive.Truncated ObservableDoneRel source
      (run code steps state) := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hSteps
  rw [run_add]
  exact forward_bind (fun _ => rfl) h

end OpenEvm
end Solidus
end EvmCompiler
