import EvmCompiler.Solidus.Pinned

/-!
# Deciding `ContextPinned`

The compiler checks the condition before it returns an image. The check is not
part of the claim: `contextPinned?_sound` ties it to the frozen definition.
-/

namespace EvmCompiler
namespace Solidus

open Solidity Solidity.RawAst
open Solidity.Frontend hiding Name Word CallKind

instance (image : List UInt8) (context : ObjectBuiltinContext)
    (name : Name) (content : List UInt8) :
    Decidable (Located image context name content) := by
  unfold Located
  infer_instance

instance (context : ObjectBuiltinContext) (use : Name × Name) :
    Decidable (Resolved context use) := by
  unfold Resolved
  infer_instance

def contextNames (context : ObjectBuiltinContext) : List Name :=
  context.layout.entries.map (fun entry => entry.name) ++
    context.dataSizes.map Prod.fst ++ context.dataOffsets.map Prod.fst ++
      (context.selfSize?.map Prod.fst).toList

def payloadPinned?
    (child? : Name → Immutables → Option Compiled)
    (json : Lean.Json) (selection : Selection)
    (image : List UInt8) (context : ObjectBuiltinContext)
    (entry : Name × Payload) : Bool :=
  match entry.2 with
  | .data bytes => decide (Located image context entry.1 bytes)
  | .object child =>
      match child? child.name blank,
          decodeSelectedIr json
            { selection with objectSelector := .named child.name } with
      | some compiled, .ok selected =>
          selected.root == child &&
            decide (Located image context entry.1 compiled.bytes) &&
              (!(builtinUses child).any (fun use => use.1 == "loadimmutable") ||
                (child? child.name probe).isSome)
      | _, _ => false

def contextPinned?
    (child? : Name → Immutables → Option Compiled)
    (json : Lean.Json) (selection : Selection) (root : Raw.Object)
    (values : Immutables) (image : List UInt8) (context : ObjectBuiltinContext) : Bool :=
  (match selectUniqueContract json selection >>= fun chosen =>
      metadataLinkerSymbols? chosen.2.2 with
    | .ok symbols => decide (symbols = context.linkerSymbols)
    | .error _ => false) &&
  decide (context.size? root.name =
    some (EvmYul.UInt256.ofNat image.length)) &&
  (context.offset? root.name).all (fun offset => offset.toNat == 0) &&
  (namedPayloads root).all
    (payloadPinned? child? json selection image context) &&
  (contextNames context).all (fun name =>
    decide (name = root.name ∨
      name ∈ (namedPayloads root).map Prod.fst)) &&
  context.immutableValues.all (fun entry =>
    decide (entry.2 = values entry.1)) &&
  (builtinUses root).all (fun use =>
    decide (use.1 = "setimmutable" →
      ObjectBuiltinContext.collectImmutableReferences
        context.immutableReferences use.2 = childSlots child? root use.2)) &&
  (builtinUses root).all (fun use => decide (Resolved context use))

theorem mem_contextNames {context : ObjectBuiltinContext} {name : Name}
    (h : (context.size? name).isSome ∨ (context.offset? name).isSome) :
    name ∈ contextNames context := by
  simp only [ObjectBuiltinContext.size?, ObjectBuiltinContext.offset?,
    ObjectBuiltinContext.findDataSize?, ObjectBuiltinContext.findDataOffset?,
    ObjectBuiltinContext.findSelfSize?, ObjectLayout.size?, ObjectLayout.offset?,
    ObjectLayout.findEntry?] at h
  simp only [contextNames, List.mem_append, List.mem_map]
  grind

theorem contextPinned?_sound
    {child? : Name → Immutables → Option Compiled}
    {json : Lean.Json} {selection : Selection} {root : Raw.Object}
    {values : Immutables} {image : List UInt8}
    {context : ObjectBuiltinContext}
    (h : contextPinned? child? json selection root values image context = true) :
    ContextPinned child? json selection root values image context := by
  unfold contextPinned? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hLib, hSize⟩, hOffset⟩, hPayloads⟩, hNames⟩, hLoads⟩, hStores⟩,
    hUses⟩ := h
  refine
    { libraries := ?_
      self := ⟨hSize, hOffset⟩
      data := ?_
      objects := ?_
      fillable := ?_
      nothingElse := fun name hName => hNames name (mem_contextNames hName)
      loads := ?_
      stores := fun name hMem => hStores _ hMem rfl
      resolved := hUses }
  · split at hLib
    · rename_i symbols hSymbols
      rw [hSymbols, of_decide_eq_true hLib]
    · simp at hLib
  · intro name bytes hMem
    have := hPayloads _ hMem
    simpa [payloadPinned?] using this
  · intro name child hMem
    have hEntry := hPayloads _ hMem
    simp only [payloadPinned?] at hEntry
    split at hEntry
    · rename_i compiled selected hChild hDecode
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hEntry
      exact ⟨compiled, selected, hChild, hDecode, hEntry.1.1, hEntry.1.2⟩
    · simp at hEntry
  · intro name child hMem hLoads
    have hEntry := hPayloads _ hMem
    simp only [payloadPinned?] at hEntry
    split at hEntry
    · simp only [Bool.and_eq_true, hLoads, Bool.not_true, Bool.false_or]
        at hEntry
      exact hEntry.2
    · simp at hEntry
  · intro name value hValue
    unfold ObjectBuiltinContext.findImmutableValue? at hValue
    cases hFind :
        context.immutableValues.find? fun entry => entry.fst == name with
    | none => simp [hFind] at hValue
    | some entry =>
        simp [hFind] at hValue
        have hName : entry.fst = name := by
          simpa using List.find?_some hFind
        rw [← hValue, ← hName]
        exact hLoads entry (List.mem_of_find?_eq_some hFind)

end Solidus
end EvmCompiler
