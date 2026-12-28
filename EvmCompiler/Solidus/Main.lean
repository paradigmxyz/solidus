import EvmCompiler.Solidus.Defs

/-!
# The program that prints the bytes

The theorems are about `Solidus.compile?`. This program is how its result gets
out: read a solc Standard JSON output, compile one object, print the bytes in
hex. It is frozen and has nothing else in it, so what it prints is what the
theorems are about. `solidus-backend` has the timings, reports and unlinked
images, and stays free to change.
-/

namespace EvmCompiler.Solidus

def hexByte (byte : UInt8) : String :=
  String.ofList [Nat.digitChar (byte.toNat / 16), Nat.digitChar (byte.toNat % 16)]

def objectSelector : String → Solidity.RawAst.ObjectSelector
  | "creation" => .creation
  | "runtime" => .runtime
  | name => .named name

/-- Everything the program prints, or `none` if the compiler refuses. -/
def output? (rawJson source contract object : String) : Option String := do
  let bytes ← compile? rawJson
    { source? := some source
      contract? := some contract
      objectSelector := objectSelector object
      astOutput := "irOptimizedAst" }
  some (String.join (bytes.map hexByte))

end EvmCompiler.Solidus

def main : List String → IO UInt32
  | [path, source, contract, object] => do
      match EvmCompiler.Solidus.output? (← IO.FS.readFile path) source contract object with
      | some hex =>
          IO.println hex
          return 0
      | none =>
          IO.eprintln "the compiler refuses this contract"
          return 1
  | _ => do
      IO.eprintln "usage: solidus RAW_STANDARD_JSON SOURCE CONTRACT (creation|runtime|OBJECT_NAME)"
      return 2
