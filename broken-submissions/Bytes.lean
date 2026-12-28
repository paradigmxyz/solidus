import EvmCompiler.Solidus.Defs

open EvmCompiler

def hex (byte : UInt8) : String :=
  String.ofList [Nat.digitChar (byte.toNat / 16), Nat.digitChar (byte.toNat % 16)]

def main : List String → IO Unit
  | [path, object] => do
      let input ← IO.FS.readFile path
      let object := if object == "creation" then .creation else .runtime
      match Solidus.compile? input { objectSelector := object, astOutput := "irOptimizedAst" } with
      | some bytes => IO.println (String.join (bytes.map hex))
      | none => IO.println "refused"
  | _ => throw (IO.userError "usage: Bytes.lean INPUT creation|runtime")
