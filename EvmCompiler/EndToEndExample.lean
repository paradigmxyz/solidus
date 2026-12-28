import EvmCompiler.EndToEnd

/-!
# The condition can be met

`deploy_then_call` speaks about sources that deploy a contract. This is the usual
constructor, and it does, for every layout that is right.
-/

namespace EvmCompiler
namespace Solidus

open Solidity.RawAst Solidity.RawAst.Raw

/-- `codecopy(0, dataoffset(name), datasize(name))  return(0, datasize(name))` -/
def plainConstructor (name : Solidity.Frontend.Name) : List Raw.Stmt :=
  let start := Raw.Expr.literal (.number (EvmYul.UInt256.ofNat 0))
  let ask := fun builtin => Raw.Expr.functionCall builtin [.literal (.stringLit name)]
  [.expressionStatement (.functionCall "codecopy"
      [start, ask "dataoffset", ask "datasize"]),
    .expressionStatement (.functionCall "return" [start, ask "datasize"])]

theorem copy_then_read {image content : List UInt8} {offset : Nat} {memory : ByteArray}
    (hSmall : content.length < 2 ^ 64)
    (hAt : (image.drop offset).take content.length = content) :
    ((Assembly.Bytecode.ofList image).write offset memory 0 content.length).readWithPadding
      0 content.length = Assembly.Bytecode.ofList content := by
  have hZeroes : Assembly.Bytecode.ofList [] = ffi.ByteArray.zeroes ⟨0⟩ := by
    simp [Assembly.Bytecode.ofList, ffi.ByteArray.zeroes]
  by_cases hEmpty : content.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp hEmpty
    simp [ByteArray.write, ByteArray.readWithPadding, ByteArray.readWithoutPadding]
    exact hZeroes.symm
  have hInside : offset + content.length ≤ image.length := by
    have := congrArg List.length hAt
    simp at this
    omega
  have hSource : (Assembly.Bytecode.ofList image).size = image.length := by
    simp [Assembly.Bytecode.ofList, ByteArray.size]
  have hWritten : ((Assembly.Bytecode.ofList image).write offset memory 0
      content.length).data.toList = content ++ memory.data.toList.drop content.length := by
    unfold ByteArray.write
    rw [if_neg hEmpty, if_neg (by omega)]
    have h₁ : min content.length ((Assembly.Bytecode.ofList image).size - offset) =
        content.length := by omega
    have h₂ : min memory.size (0 + content.length) - (0 + content.length) = 0 := by omega
    simp only [h₁, h₂, Nat.zero_sub, Nat.add_zero]
    simp [ByteArray.copySlice, Assembly.Bytecode.ofList]
    rw [hAt, show offset + content.length - image.length - (offset - image.length) = 0 by omega,
      show min content.length (image.length - offset) = content.length by omega,
      List.take_zero, List.nil_append]
    congr 1
    exact List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)
  generalize (Assembly.Bytecode.ofList image).write offset memory 0 content.length =
    written at hWritten
  have hSize : content.length ≤ written.size := by
    have := congrArg List.length hWritten
    rw [List.length_append, Array.length_toList] at this
    change content.length ≤ written.data.size
    omega
  have hRead : written.readWithoutPadding 0 content.length =
      Assembly.Bytecode.ofList content := by
    unfold ByteArray.readWithoutPadding
    rw [if_neg (by omega)]
    apply ByteArray.ext
    apply Array.ext'
    simp [Nat.min_eq_left hSize, hWritten, Assembly.Bytecode.ofList]
  unfold ByteArray.readWithPadding
  rw [if_neg (by omega), hRead]
  have hLength : (Assembly.Bytecode.ofList content).size = content.length := by
    simp [Assembly.Bytecode.ofList, ByteArray.size]
  simp only [hLength]
  apply ByteArray.ext
  apply Array.ext'
  simp [ffi.ByteArray.zeroes]

theorem codecopy_eval (fuel : Nat) (shared : EvmYul.SharedState .Yul)
    (vars : EvmYul.Yul.VarStore) (start offset size : EvmYul.UInt256) :
    Yul.InteractionSemantics.primitiveSemantics.eval (fuel + 2) (.Ok shared vars)
        .CODECOPY [start, offset, size] =
      .done (.ok (.Ok (shared.codeBytesCopy start offset size) vars, [])) := by
  have hCall : EvmYul.Yul.primCall (fuel + 1) (.Ok shared vars) .CODECOPY
      [start, offset, size] =
        .ok (.Ok (shared.codeBytesCopy start offset size) vars, []) := by
    have hStep : EvmYul.step (τ := .Yul) .CODECOPY none (.Ok shared vars)
        [start, offset, size] =
          .ok (.Ok (shared.codeBytesCopy start offset size) vars, none) := rfl
    simp [EvmYul.Yul.primCall, hStep]
  change (match EvmYul.Yul.primCall (fuel + 1) _ _ _ with | .ok _ => _ | .error _ => _) = _
  rw [hCall]

theorem return_eval (fuel : Nat) (shared : EvmYul.SharedState .Yul)
    (vars : EvmYul.Yul.VarStore) (start size : EvmYul.UInt256) :
    Yul.InteractionSemantics.primitiveSemantics.eval (fuel + 2) (.Ok shared vars)
        .RETURN [start, size] =
      let after : Yul.InteractionSemantics.State := .Ok
        { shared with toMachineState := shared.toMachineState.evmReturn start size } vars
      .done (.error { exception := .YulHalt after ⟨1⟩, state := after }) := by
  have hCall : EvmYul.Yul.primCall (fuel + 1) (.Ok shared vars) .RETURN [start, size] =
      .error (.YulHalt (.Ok { shared with
        toMachineState := shared.toMachineState.evmReturn start size } vars) ⟨1⟩) := by
    have hStep : EvmYul.step (τ := .Yul) .RETURN none (.Ok shared vars) [start, size] =
        .error (.YulHalt (.Ok { shared with
          toMachineState := shared.toMachineState.evmReturn start size } vars) ⟨1⟩) := rfl
    simp [EvmYul.Yul.primCall, hStep]
  change (match EvmYul.Yul.primCall (fuel + 1) _ _ _ with | .ok _ => _ | .error _ => _) = _
  rw [hCall]
  rfl

theorem plainConstructor_run {name : Solidity.Frontend.Name} {root : Raw.Object}
    {context : Solidity.Frontend.ObjectBuiltinContext} {offset size : EvmYul.UInt256}
    {shared : EvmYul.SharedState .Yul} {fuel : Nat}
    (hCode : root.code? = some (plainConstructor name))
    (hOffset : context.offset? name = some offset)
    (hSize : context.size? name = some size) :
    ∃ after vars value state,
      Raw.SourcePreservation.rawObjectRun (fuel + 20) context root (.Ok shared default) =
          .done (.error { exception := .YulHalt (.Ok after vars) value, state }) ∧
        after.H_return =
          (shared.executionEnv.codeBytes.write offset.toNat shared.memory 0
            size.toNat).readWithPadding 0 size.toNat := by
  let copied := shared.codeBytesCopy (EvmYul.UInt256.ofNat 0) offset size
  let after : EvmYul.SharedState .Yul := { copied with
    toMachineState := copied.toMachineState.evmReturn (EvmYul.UInt256.ofNat 0) size }
  refine ⟨after, default, ⟨1⟩, .Ok after default, ?_, rfl⟩
  have hScope : Raw.SourceSemantics.functionScope? (plainConstructor name) = some [] := rfl
  simp [Raw.SourcePreservation.rawObjectRun, Raw.SourceSemantics.execObjectCode, hCode,
    Raw.SourceSemantics.execCode, Raw.SourceSemantics.execBlock, hScope]
  simp [plainConstructor, Raw.SourceSemantics.execSeq, Raw.SourceSemantics.exec,
    Raw.SourceSemantics.eval, Raw.SourceSemantics.evalValues, Raw.SourceSemantics.evalArgs,
    Raw.SourceSemantics.evalTail, Raw.SourceSemantics.evalObjectBuiltin,
    Raw.SourceSemantics.objectBuiltinNameArg?, Raw.SourceSemantics.literalWord?,
    Raw.SourceSemantics.Context.withFunctionScope, Raw.SourceSemantics.contextForObject,
    CallClass.classifyCall, CallClass.objectBuiltins, Solidity.Frontend.Primitive.ofName?,
    hSize, hOffset]
  let run := fun (state : EvmYul.SharedState .Yul) fuel op args =>
    Yul.InteractionSemantics.primitiveSemantics.eval fuel (.Ok state default) op args
  let start := EvmYul.UInt256.ofNat 0
  change (((run shared (fuel + 14 + 2) .CODECOPY [start, offset, size]).bind _).bind _).bind _ = _
  rw [show run shared _ _ _ = _ from codecopy_eval ..]
  change (((run copied (fuel + 13 + 2) .RETURN [start, size]).bind _).bind _).bind _ = _
  rw [show run copied _ _ _ = _ from return_eval ..]
  rfl

/-- The usual constructor deploys its child, for every right layout. -/
theorem plainConstructor_deploys {depth : Nat} {rawJson : String}
    {selection : Selection} {name : Solidity.Frontend.Name} {fuel : Nat}
    {arguments : List UInt8} {base : EvmYul.SharedState .Yul}
    (hSource : ∀ json selected, Lean.Json.parse rawJson = .ok json →
      decodeSelectedIr json selection = .ok selected →
        selected.root.code? = some (plainConstructor name) ∧
          ∃ child, child.name = name ∧
            (name, Payload.object child) ∈ namedPayloads selected.root)
    (hSmall : ∀ child, child? (depth + 1) rawJson selection name blank = some child →
      child.bytes.length < 2 ^ 64) :
    Deploys (depth + 1) rawJson selection name (fuel + 19) arguments base := by
  intro json selected image context hJson hSelected hPinned replies ending hRun
  obtain ⟨hCode, child, hName, hChild⟩ := hSource json selected hJson hSelected
  obtain ⟨compiled, _, hCompiled, _, _, hSize, hOffset⟩ := hPinned.objects name child hChild
  rw [hName] at hCompiled
  have hSmall := hSmall compiled hCompiled
  cases hAt : context.offset? name with
  | none => simp [hAt] at hOffset
  | some offset =>
    simp only [hAt, Option.any_some, beq_iff_eq] at hOffset
    obtain ⟨after, vars, value, state, hEnds, hReturned⟩ :=
      plainConstructor_run (fuel := fuel)
        (shared := Yul.Source.Installation.installContractWithCodeImage default
          (Assembly.Bytecode.ofList (image ++ arguments)) base) hCode hAt hSize
    unfold installedSource at hRun
    rw [show fuel + 19 + 1 = fuel + 20 from rfl, hEnds] at hRun
    cases hRun
    refine .inl ⟨blank, compiled.bytes, ⟨compiled, hCompiled, ?_⟩, .intro ?_⟩
    · exact deployed_image hCompiled hCompiled
    · rw [hReturned]
      have hWord : (EvmYul.UInt256.ofNat compiled.bytes.length).toNat =
          compiled.bytes.length := by
        change compiled.bytes.length % EvmYul.UInt256.size = _
        exact Nat.mod_eq_of_lt (Nat.lt_trans hSmall (by decide))
      rw [hWord]
      refine copy_then_read hSmall ?_
      by_cases hNone : compiled.bytes.length = 0
      · simp [List.length_eq_zero_iff.mp hNone]
      have hInside : offset.toNat + compiled.bytes.length ≤ image.length := by
        have := congrArg List.length hOffset
        simp at this
        omega
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact hOffset

end Solidus
end EvmCompiler
