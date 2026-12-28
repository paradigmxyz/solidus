import EvmCompiler.Assembly.Bytecode
import EvmCompiler.Solidity.RawAstSourceSemantics

/-!
# What the object builtins mean

`compile_correct` runs the source against an `ObjectBuiltinContext`. This file
says which contexts are right for a given input and emitted image, and what it
means to fill in immutables at deployment.
-/

namespace EvmCompiler
namespace Solidus

open Solidity Solidity.RawAst
open Solidity.Frontend hiding Name Word CallKind

deriving instance BEq for Raw.Literal
deriving instance DecidableEq for ImmutableReference
deriving instance BEq for Raw.Expr, Raw.SwitchCaseValue, Raw.Stmt
deriving instance BEq for Raw.Object, Raw.ObjectItem

/-- What the compiler returns. `slots` are the places in the object's own code
where the value of each immutable it loads is stored. -/
structure Compiled where
  bytes : List UInt8
  context : ObjectBuiltinContext
  slots : List (Name × List ImmutableReference)

/-- The value of each immutable in the emitted code. -/
abbrev Immutables := Name → Word

/-- What a compiler emits for creation code to fill in: every slot holds zero. -/
def blank : Immutables := fun _ => EvmYul.UInt256.ofNat 0

/-- A nonzero value that depends on the immutable's name. The compiler must
accept it, so it cannot avoid saying where the slots are by refusing every
value but zero. -/
def probe : Immutables := fun name =>
  EvmYul.UInt256.ofNat (name.foldl (fun code char => 257 * code + char.toNat) 1)

/-- Write one word at each place. -/
def fillWord (value : Word) (bytes : List UInt8)
    (places : List ImmutableReference) : List UInt8 :=
  places.foldl
    (fun bytes place =>
      bytes.take place.start ++ Assembly.Bytecode.encodeWord32 value ++
        bytes.drop (place.start + 32))
    bytes

/-- What a constructor does to the code it deploys. -/
def fillSlots (values : Immutables) (compiled : Compiled) : List UInt8 :=
  compiled.slots.foldl
    (fun bytes slot => fillWord (values slot.1) bytes slot.2) compiled.bytes

/-- What a `datasize` or `dataoffset` name denotes. -/
inductive Payload where
  | data (bytes : List UInt8)
  | object (child : Raw.Object)

/-- Every name visible inside an object, with nested names dotted. -/
def namedPayloadsFuel : Nat → Raw.Object → List (Name × Payload)
  | 0, _ => []
  | fuel + 1, object =>
      object.subObjects.flatMap fun item =>
        match item with
        | .data none _ => []
        | .data (some name) bytes =>
            if Frontend.Name.objectPathComponent? name then [(name, .data bytes)] else []
        | .object child =>
            if Frontend.Name.objectPathComponent? child.name then
              (child.name, .object child) ::
                (namedPayloadsFuel fuel child).map fun entry =>
                  (child.name ++ "." ++ entry.1, entry.2)
            else []

def namedPayloads (object : Raw.Object) : List (Name × Payload) :=
  namedPayloadsFuel maxDecodeFuel object

mutual
  def exprBuiltinUses : Raw.Expr → List (Name × Name)
    | .literal _ => []
    | .identifier _ => []
    | .functionCall callee args =>
        (match args with
          | [arg] | [_, arg, _] =>
              match Raw.SourceSemantics.objectBuiltinNameArg? arg with
              | some name => [(callee, name)]
              | none => []
          | _ => []) ++ exprListBuiltinUses args

  def exprListBuiltinUses : List Raw.Expr → List (Name × Name)
    | [] => []
    | expr :: rest => exprBuiltinUses expr ++ exprListBuiltinUses rest
end

mutual
  def stmtBuiltinUses : Raw.Stmt → List (Name × Name)
    | .block stmts => stmtListBuiltinUses stmts
    | .variableDeclaration _ none => []
    | .variableDeclaration _ (some value) => exprBuiltinUses value
    | .assignment _ value => exprBuiltinUses value
    | .expressionStatement expr => exprBuiltinUses expr
    | .functionDefinition _ _ _ body => stmtListBuiltinUses body
    | .switch scrutinee cases default =>
        exprBuiltinUses scrutinee ++ caseListBuiltinUses cases ++
          stmtListBuiltinUses default
    | .forLoop pre condition post body =>
        stmtListBuiltinUses pre ++ exprBuiltinUses condition ++
          stmtListBuiltinUses post ++ stmtListBuiltinUses body
    | .ifThen condition body =>
        exprBuiltinUses condition ++ stmtListBuiltinUses body
    | .break => []
    | .continue => []
    | .leave => []

  def stmtListBuiltinUses : List Raw.Stmt → List (Name × Name)
    | [] => []
    | stmt :: rest => stmtBuiltinUses stmt ++ stmtListBuiltinUses rest

  def caseListBuiltinUses :
      List (Raw.SwitchCaseValue × List Raw.Stmt) → List (Name × Name)
    | [] => []
    | (_, body) :: rest => stmtListBuiltinUses body ++ caseListBuiltinUses rest
end

/-- Pairs of builtin and name, for every builtin call in an object's own code. -/
def builtinUses (object : Raw.Object) : List (Name × Name) :=
  stmtListBuiltinUses (object.code?.getD [])

/-- The names in an object's own code that some builtin must resolve. -/
def Resolved (context : ObjectBuiltinContext) (use : Name × Name) : Prop :=
  (use.1 = "datasize" → (context.size? use.2).isSome) ∧
    (use.1 = "dataoffset" → (context.offset? use.2).isSome) ∧
      (use.1 = "linkersymbol" → (context.findLinkerSymbol? use.2).isSome) ∧
        (use.1 = "loadimmutable" → (context.findImmutableValue? use.2).isSome)

/-- `content` is what the context says the name is, and it sits in the image. -/
def Located (image : List UInt8) (context : ObjectBuiltinContext)
    (name : Name) (content : List UInt8) : Prop :=
  context.size? name = some (EvmYul.UInt256.ofNat content.length) ∧
    ((context.offset? name).any fun offset =>
      (image.drop offset.toNat).take content.length == content) = true

/-- The slots for an immutable in the objects directly inside this one. -/
def childSlots (child? : Name → Immutables → Option Compiled) (root : Raw.Object)
    (name : Name) : List ImmutableReference :=
  root.subObjects.flatMap fun item =>
    match item with
    | .data _ _ => []
    | .object child =>
        match child? child.name blank with
        | none => []
        | some compiled =>
            ObjectBuiltinContext.collectImmutableReferences compiled.slots name

/-- The context is settled by the input JSON, the immutables and the emitted
image. `child?` is the compiler itself, applied to a named object of the same
contract. -/
structure ContextPinned (child? : Name → Immutables → Option Compiled)
    (json : Lean.Json) (selection : Selection) (root : Raw.Object)
    (values : Immutables) (image : List UInt8)
    (context : ObjectBuiltinContext) : Prop where
  libraries :
    (selectUniqueContract json selection >>= fun chosen =>
      metadataLinkerSymbols? chosen.2.2) = .ok context.linkerSymbols
  self :
    context.size? root.name = some (EvmYul.UInt256.ofNat image.length) ∧
      ((context.offset? root.name).all fun offset => offset.toNat == 0) = true
  data : ∀ name bytes, (name, Payload.data bytes) ∈ namedPayloads root →
    Located image context name bytes
  objects : ∀ name child, (name, Payload.object child) ∈ namedPayloads root →
    ∃ compiled selected,
      child? child.name blank = some compiled ∧
        decodeSelectedIr json
          { selection with objectSelector := .named child.name } =
            .ok selected ∧
          (selected.root == child) = true ∧
            Located image context name compiled.bytes
  fillable : ∀ name child, (name, Payload.object child) ∈ namedPayloads root →
    (builtinUses child).any (fun use => use.1 == "loadimmutable") = true →
      (child? child.name probe).isSome
  nothingElse : ∀ name,
    (context.size? name).isSome ∨ (context.offset? name).isSome →
      name = root.name ∨ name ∈ (namedPayloads root).map Prod.fst
  loads : ∀ name value,
    context.findImmutableValue? name = some value → value = values name
  stores : ∀ name, ("setimmutable", name) ∈ builtinUses root →
    ObjectBuiltinContext.collectImmutableReferences
      context.immutableReferences name = childSlots child? root name
  resolved : ∀ use ∈ builtinUses root, Resolved context use

end Solidus
end EvmCompiler
