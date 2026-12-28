import EvmCompiler.Solidity.ImmutablePatch
import EvmCompiler.Solidity.RawAstPublic
import EvmCompiler.Solidity.StackHeadroomEndToEnd
import EvmCompiler.Solidus.Pinned
import EvmCompiler.Solidity.VersionCheck

/-!
# Code with its immutables filled in

`compileImage?` compiles one object with given immutable values. The image it
returns is the blank image with its slots filled, and it is assembled the same
way as a blank image, so the end-to-end proof covers it.
-/

namespace EvmCompiler
namespace Solidity
namespace Frontend

def Object.immutableEntries (object : Object) (values : Name → Word) :
    List (Name × Word) :=
  object.loadImmutableNames.map fun name => (name, values name)

/-- The compiled object, with the given values in its immutable slots. -/
def Object.withImmutables? (object : Object)
    (base : VerifiedStackObjectArtifact) (values : Name → Word) :
    Option VerifiedStackObjectArtifact :=
  let entries := object.immutableEntries values
  if entries = base.computed.context.immutableValues then
    some base
  else do
    let code ←
      object.compileVerifiedStackCodeArtifactWithImmutableValues?
        base.computed.context entries
    some (.mk
      { base.computed with
        context :=
          { base.computed.context with immutableValues := entries }
        code := code.bytes
        markerCode := code.immutableMarkerBytes }
      { base.image with bytes := code.bytes ++ base.computed.payload }
      code base.children)

theorem Object.withImmutables?_parts {object : Object}
    {base artifact : VerifiedStackObjectArtifact} {values : Name → Word}
    (hBase : object.Assembled base)
    (hValues : object.withImmutables? base values = some artifact) :
    object.Assembled artifact ∧
      object.compileVerifiedStackCodeArtifactWithImmutableValues?
          base.computed.context (object.immutableEntries values) =
        some artifact.codeArtifact ∧
      artifact.computed.context.linkerSymbols =
        base.computed.context.linkerSymbols ∧
      artifact.image.bytes =
        artifact.codeArtifact.bytes ++ base.computed.payload := by
  unfold Object.withImmutables? at hValues
  dsimp only at hValues
  split at hValues
  · rename_i hSame
    obtain rfl := Option.some.inj hValues
    refine ⟨hBase, ?_, rfl, hBase.2⟩
    unfold Object.compileVerifiedStackCodeArtifactWithImmutableValues?
    rw [hSame]
    exact hBase.1
  · obtain ⟨code, hCode, hArtifact⟩ := Option.bind_eq_some_iff.mp hValues
    obtain rfl := Option.some.inj hArtifact
    exact ⟨⟨hCode, rfl⟩, hCode, rfl, rfl⟩

theorem fillWord_eq (value : Word) :
    ∀ (places : List ImmutableReference) (bytes : List UInt8),
      Solidus.fillWord value bytes places =
        Bytecode.patchImmutableReferences value bytes places
  | [], _ => rfl
  | place :: rest, bytes => by
      have hLength : (Assembly.Bytecode.encodeWord32 value).length = 32 :=
        Assembly.Bytecode.encodeWord32_length value
      have := fillWord_eq value rest
        (Bytecode.patchBytesAt place.start
          (Assembly.Bytecode.encodeWord32 value) bytes)
      rw [Bytecode.patchImmutableReferences, ← this]
      simp [Solidus.fillWord, Bytecode.patchBytesAt, hLength]

theorem immutableEntries_find? (values : Name → Word) (name : Name) :
    ∀ names : List Name, name ∈ names →
      ((names.map fun n => (n, values n)).find? fun e => e.fst == name) =
        some (name, values name)
  | [], hMem => by simp at hMem
  | head :: rest, hMem => by
      by_cases hEq : head = name
      · subst hEq
        simp
      · rcases List.mem_cons.mp hMem with rfl | hRest
        · exact absurd rfl hEq
        · simpa [List.find?_cons, hEq] using
            immutableEntries_find? values name rest hRest

theorem fillSlots_eq (values : Name → Word) (names : List Name) :
    ∀ (slots : List (Name × List ImmutableReference)) (bytes : List UInt8),
      (∀ slot ∈ slots, slot.1 ∈ names) →
      slots.foldl
          (fun bytes slot =>
            Solidus.fillWord (values slot.1) bytes slot.2) bytes =
        Bytecode.patchImmutables bytes slots
          (names.map fun name => (name, values name))
  | [], _, _ => rfl
  | (name, places) :: rest, bytes, hNames => by
      rw [Bytecode.patchImmutables,
        immutableEntries_find? values name names
          (hNames (name, places) (List.mem_cons_self ..))]
      simp only [List.foldl_cons]
      rw [fillWord_eq]
      exact fillSlots_eq values names rest _
        fun slot hSlot => hNames slot (List.mem_cons_of_mem _ hSlot)

theorem immutableReferenceEntriesFromCodes_names
    (zeroBytes markerBytes : List UInt8) :
    ∀ entries : List (Name × Word),
      (Bytecode.immutableReferenceEntriesFromCodes zeroBytes markerBytes
        entries).map Prod.fst = entries.map Prod.fst
  | [] => rfl
  | (name, value) :: rest => by
      simp [Bytecode.immutableReferenceEntriesFromCodes,
        immutableReferenceEntriesFromCodes_names zeroBytes markerBytes rest]

theorem immutableEntries_blank :
    ∀ names : List Name,
      (names.map fun name => (name, Solidus.blank name)) =
        ImmutableReference.zeroEntries names
  | [] => rfl
  | name :: rest => by
      rw [List.map_cons, immutableEntries_blank rest]
      rfl

theorem Object.withImmutables?_blank {object : Object}
    {linkerSymbols : List (Name × Word)}
    {base : VerifiedStackObjectArtifact}
    (hBase : object.compileVerifiedStackObjectArtifactWithLinkerSymbols?
      linkerSymbols = some base) :
    object.withImmutables? base Solidus.blank = some base := by
  have hEntries : object.immutableEntries Solidus.blank =
      base.computed.context.immutableValues := by
    rw [Object.compileVerifiedStackObjectArtifactWithLinkerSymbols?_context_immutableValues
      hBase]
    exact immutableEntries_blank _
  unfold Object.withImmutables?
  exact if_pos hEntries

/-- Filling the slots of the blank image gives the image compiled with those
values. -/
theorem Object.fillSlots_withImmutables? {object : Object}
    {linkerSymbols : List (Name × Word)}
    {base artifact : VerifiedStackObjectArtifact} {values : Name → Word}
    (hBase : object.compileVerifiedStackObjectArtifactWithLinkerSymbols?
      linkerSymbols = some base)
    (hValues : object.withImmutables? base values = some artifact) :
    (base.ownImmutableReferences object).foldl
        (fun bytes slot => Solidus.fillWord (values slot.1) bytes slot.2)
        base.image.bytes = artifact.image.bytes := by
  obtain ⟨_, hCode, _, hImage⟩ :=
    Object.withImmutables?_parts (Object.assembled_of_compile hBase) hValues
  rw [fillSlots_eq values object.loadImmutableNames, hImage]
  · exact Object.patchImmutables_image_compileWithImmutableValues?_ofCompile
      hBase hCode
  · intro slot hSlot
    have hName := List.mem_map_of_mem (f := Prod.fst) hSlot
    unfold VerifiedStackObjectArtifact.ownImmutableReferences at hName
    rwa [immutableReferenceEntriesFromCodes_names,
      ImmutableReference.markerEntriesFromNat_map_fst] at hName

end Frontend

/-- Compile the selected object with the given immutable values. Fail-closed:
the stack-headroom certificate of the returned code must check. -/
def compileImage? (rawJson : String) (selection : RawAst.Selection)
    (values : Solidus.Immutables) : Option Solidus.Compiled := do
  let program ← RawAst.decodeAndElaborateSolcIr? rawJson selection
  let base ← RawAst.compileArtifactFromRawSolcIr? rawJson selection
  let artifact ← program.object.withImmutables? base values
  let _ ← artifact.stackHeadroomCert?
  guard (programHas program.object.evmVersion
    artifact.codeArtifact.compact.program)
  some
    { bytes := artifact.image.bytes
      context := artifact.computed.context
      slots := base.ownImmutableReferences program.object }

theorem compileImage?_parts {rawJson : String}
    {selection : RawAst.Selection} {values : Solidus.Immutables}
    {compiled : Solidus.Compiled}
    (hCompile : compileImage? rawJson selection values = some compiled) :
    ∃ program linkerSymbols base artifact cert,
      RawAst.decodeAndElaborateSolcIr? rawJson selection = some program ∧
        RawAst.decodeLinkerSymbols? rawJson selection = some linkerSymbols ∧
        RawAst.compileArtifactFromRawSolcIr? rawJson selection = some base ∧
        program.compileArtifactWithLinkerSymbols? linkerSymbols = some base ∧
        program.object.withImmutables? base values = some artifact ∧
        artifact.stackHeadroomCert? = some cert ∧
        programHas program.object.evmVersion
          artifact.codeArtifact.compact.program = true ∧
        compiled =
          { bytes := artifact.image.bytes
            context := artifact.computed.context
            slots := base.ownImmutableReferences program.object } := by
  simp only [compileImage?, bind, Option.bind_eq_some_iff] at hCompile
  obtain ⟨program, hProgram, base, hBase, artifact, hArtifact, cert, hCert, _,
    hGuard, hCompiled⟩ := hCompile
  have hHas : programHas program.object.evmVersion
      artifact.codeArtifact.compact.program = true := by
    by_contra hNo
    simp [guard, hNo] at hGuard
  obtain ⟨decoded, linkerSymbols, hDecoded, hLinker, hLinked⟩ :=
    RawAst.compileArtifactFromRawSolcIr?_decoded hBase
  obtain rfl : decoded = program :=
    Option.some.inj (hDecoded.symm.trans hProgram)
  exact ⟨decoded, linkerSymbols, base, artifact, cert, hDecoded, hLinker, hBase,
    hLinked, hArtifact, hCert, hHas, (Option.some.inj hCompiled).symm⟩

/-- The blank image with its slots filled is the image compiled with those
values. -/
theorem compileImage?_fill {rawJson : String}
    {selection : RawAst.Selection} {values : Solidus.Immutables}
    {empty filled : Solidus.Compiled}
    (hEmpty : compileImage? rawJson selection Solidus.blank = some empty)
    (hFilled : compileImage? rawJson selection values = some filled) :
    filled.bytes = Solidus.fillSlots values empty := by
  obtain ⟨program, _, base, artifact, _, hProgram, _, hBase, hLinked, hArtifact,
    _, _, rfl⟩ := compileImage?_parts hEmpty
  obtain ⟨program', _, base', artifact', _, hProgram', _, hBase', hLinked',
    hArtifact', _, _, rfl⟩ := compileImage?_parts hFilled
  obtain rfl : program = program' :=
    Option.some.inj (hProgram.symm.trans hProgram')
  obtain rfl : base = base' := Option.some.inj (hBase.symm.trans hBase')
  obtain rfl : base = artifact :=
    Option.some.inj
      ((Frontend.Object.withImmutables?_blank hLinked).symm.trans hArtifact)
  exact (Frontend.Object.fillSlots_withImmutables? hLinked hArtifact').symm

end Solidity
end EvmCompiler
