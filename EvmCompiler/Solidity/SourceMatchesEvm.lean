import EvmCompiler.Solidus.Defs

/-!
# The claim with nothing in the middle

For a source run that finishes without asking the outside anything, the public
theorem says the EVM ends the same way, or fails where the source fails, or
runs out of gas. No interpreter of bytes other than `EVM.X` is mentioned, and
the proof picks nothing.

With outside calls there is no such short form. "Some replies make them agree"
would accept code that never makes the call, because a made-up reply can carry
any result. That is why `BytesMatch` holds the source to the bytes for every
reply first.
-/

namespace EvmCompiler
namespace Solidus

inductive EndsAlike
    (source : Except Yul.InteractionSemantics.Failure Yul.InteractionSemantics.State)
    (evm : Except Assembly.EVMException
      (EvmYul.EVM.ExecutionResult Assembly.EVMState)) : Prop where
  | same {final} :
      ObservableDoneRel source final →
      Assembly.GasfulBridge.DoneRel evm final → EndsAlike source evm
  | bothFail {failure error} :
      source = .error failure → ForwardedException failure.exception →
      evm = .error error → error ≠ .OutOfFuel → EndsAlike source evm
  | outOfGas :
      Assembly.GasfulBridge.OutOfGasFrameSemantics evm → EndsAlike source evm

theorem BytesMatch.source_matches_evm
    {ending : Except Yul.InteractionSemantics.Failure Yul.InteractionSemantics.State}
    {bytes : List UInt8} {base : EvmYul.SharedState .Yul}
    {initial : Assembly.EVMState}
    {version : Yul.SolcValidation.EvmVersion}
    (hMatch : BytesMatch version (.done ending) bytes base initial)
    (hFinished : ∀ failure, ending = .error failure →
      ¬ Yul.FunctionsInteractionPrimitive.Truncated failure) :
    ∃ enough, ∀ steps, enough ≤ steps →
      EndsAlike ending
        (EvmYul.EVM.X steps
          (EvmYul.EVM.D_J (Assembly.Bytecode.ofList bytes) (EvmYul.UInt256.ofNat 0))
          initial) := by
  obtain ⟨_, enough, hMatch⟩ := hMatch
  refine ⟨enough, fun steps hSteps => ?_⟩
  obtain ⟨hSource, replies, hEvm⟩ := hMatch steps hSteps
  generalize OpenEvm.run _ _ _ = run at hSource hEvm
  cases hSource with
  | truncated hTruncated => exact absurd hTruncated (hFinished _ rfl)
  | done hDone =>
      cases hEvm with
      | completed hExec hSame =>
          cases hExec
          exact .same hDone hSame
      | exceptionalFrame hFuel _ _ _ hError hExec =>
          cases hExec
          cases hDone with
          | error hForwarded _ => exact .bothFail rfl hForwarded hError hFuel
      | outOfGas hGas _ => exact .outOfGas hGas

end Solidus
end EvmCompiler
