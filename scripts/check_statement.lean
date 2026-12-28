/-
  Is the submitted theorem the one we wrote?

  Run:  lake env lean --run scripts/check_statement.lean TRUSTED SUBMITTED

  Each argument is a `.lake/build/lib/lean` directory. TRUSTED is a build of
  this repository's own main branch; SUBMITTED is a build of the submission.

  The theorems are read as the kernel has them, not as source text, and must be
  the same term. So must every definition they reach, down to the axioms of
  Lean. Only the compiler may differ, and only in its body. Renamed, rewritten
  or shadowed definitions, notation, macros and instances all show up here as a
  different term, wherever they come from, so there is no list of files to keep.

  Then the kernel checks the submission's proof again, from the packages up.
  Building a file is not enough: an option can switch the kernel off, and
  `#print axioms` does not notice. (Lean's `Environment.replay` would do this,
  but in 4.28 it cannot tell apart private names from two modules.)

  Last, what runs must be what was proved. The program that prints the bytes is
  compared like the theorems, so it prints what the compiler returns. And Lean
  can run other code than a definition says. A lemma that allows it has to pass
  the kernel like the rest; the other ways have no proof, so main must have them.
-/
import Lean
open Lean

namespace CheckStatement

/-- The program that prints the bytes. -/
def program : Name := `main

def theorems : List Name :=
  [ `EvmCompiler.Solidus.compile_correct
  , `EvmCompiler.Solidus.compile_correct_creation ]

/-- The compiler. Its type is compared and its body is not. -/
def compiler : List Name := [ `EvmCompiler.Solidus.compile? ]

def allowedAxioms : List Name := [ ``propext, ``Classical.choice, ``Quot.sound ]

/-- What a constant means, apart from its type. -/
def meaning (info : ConstantInfo) : Array Expr × List Name :=
  match info with
  | .thmInfo _ | .axiomInfo _ | .quotInfo _ => (#[], [])
  | .defnInfo d => (#[d.value], [])
  | .opaqueInfo o => (#[o.value], [])
  | .inductInfo i => (#[], i.ctors ++ i.all)
  | .ctorInfo c => (#[], [c.induct])
  | .recInfo r => (r.rules.toArray.map (·.rhs), r.all)

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .quotInfo _ => "quotient"
  | .defnInfo _ => "definition" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

structure State where
  seen : Std.HashSet Name := {}
  wrong : Array String := #[]

partial def compare (trusted submitted : Environment) (parent name : Name) :
    StateM State Unit := do
  if (← get).seen.contains name then return
  modify fun s => { s with seen := s.seen.insert name }
  let bad (what : String) : StateM State Unit :=
    modify fun s => { s with
      wrong := s.wrong.push s!"{name} {what} (used by {parent})" }
  let some ours := trusted.find? name | bad "is not in the trusted build"
  let some theirs := submitted.find? name | bad "is missing"
  if kind ours != kind theirs then return ← bad "is a different kind of thing"
  if ours.levelParams != theirs.levelParams || ours.type != theirs.type then
    return ← bad "has a different type"
  for next in ours.type.getUsedConstants do
    compare trusted submitted name next
  if compiler.contains name then return
  let (ourParts, ourNames) := meaning ours
  let (theirParts, theirNames) := meaning theirs
  if ourParts != theirParts || ourNames != theirNames then
    return ← bad "has a different body"
  for next in ourParts.flatMap (·.getUsedConstants) ++ ourNames.toArray do
    compare trusted submitted name next

/-- Everything a constant is made of, its proof included. -/
def parts (info : ConstantInfo) : Array Name :=
  let (bodies, names) := meaning info
  let proof := match info with | .thmInfo t => #[t.value] | _ => #[]
  (#[info.type] ++ bodies ++ proof).flatMap (·.getUsedConstants) ++ names.toArray

/-- Everything the theorems and their proofs stand on. -/
partial def reach (env : Environment) (name : Name) :
    StateM (Std.HashMap Name ConstantInfo) Unit := do
  if (← get).contains name then return
  let some info := env.find? name | return
  modify (·.insert name info)
  for next in parts info do reach env next

structure Checking where
  env : Kernel.Environment
  started : Std.HashSet Name := {}

/-- Give a constant to the kernel, after everything it is made of. What the
kernel makes for itself from an inductive type must be what was submitted. -/
partial def check (submitted : Std.HashMap Name ConstantInfo) (name : Name) :
    StateT Checking (Except String) Unit := do
  if (← get).started.contains name then return
  let some info := submitted[name]? | return
  let names (n : Name) : List Name :=
    match submitted[n]? with | some i => (parts i).toList | none => []
  let group := match info with
    | .inductInfo i => i.all | .ctorInfo c => [c.induct]
    | .recInfo r => r.all | _ => []
  if let .inductInfo first := info then
    let types : List InductiveVal := first.all.filterMap fun n =>
      match submitted[n]? with
      | some (ConstantInfo.inductInfo i) => some i
      | _ => none
    let ctors := types.flatMap (·.ctors)
    let made := first.all ++ ctors
    modify fun s => { s with started := s.started.insertMany made }
    for next in made.flatMap names do
      unless made.contains next do check submitted next
    let decl := Declaration.inductDecl first.levelParams first.numParams
      (types.map fun i =>
        { name := i.name, type := i.type
          ctors := i.ctors.filterMap fun c =>
            submitted[c]?.map fun ci => { name := c, type := ci.type } }) false
    add name decl
    for n in made do same n
  else
    modify fun s => { s with started := s.started.insert name }
    if group.isEmpty then
      for next in names name do check submitted next
      match info with
      | .thmInfo t => add name (.thmDecl t)
      | .defnInfo d => add name (.defnDecl d)
      | .opaqueInfo o => add name (.opaqueDecl o)
      | .axiomInfo a => add name (.axiomDecl a)
      | _ => throw s!"unexpected constant {name}"
    else
      for next in group do check submitted next
      same name
where
  add (name : Name) (decl : Declaration) : StateT Checking (Except String) Unit := do
    match (← get).env.addDeclCore 0 decl none with
    | .ok env => modify fun s => { s with env }
    | .error _ => throw s!"the kernel rejects {name}"
  same (name : Name) : StateT Checking (Except String) Unit := do
    let some made := (← get).env.find? name | throw s!"{name} does not exist"
    let some info := submitted[name]? | return
    let (bodies, names) := meaning made
    let (bodies', names') := meaning info
    unless kind made == kind info && made.type == info.type &&
        made.levelParams == info.levelParams && bodies == bodies' && names == names' do
      throw s!"{name} is not what the kernel makes"

/-- Read a build. Its extensions are not loaded, so none of its code runs here. -/
def load (lib : System.FilePath) (packages : SearchPath) : IO Environment := do
  let modules := #[`EvmCompiler.Correctness, `EvmCompiler.Solidus.Main]
  for module in modules do
    unless ← (modToFilePath lib module "olean").pathExists do
      throw (IO.userError s!"no build of {module} in {lib}")
  searchPathRef.set (lib :: packages)
  importModules (modules.map ({ module := · })) {}

/-- The pinned packages alone, without anything the submission built. -/
def loadPackages (env : Environment) (packages : SearchPath) :
    IO Environment := do
  searchPathRef.set packages
  let mut imports := #[]
  for name in env.header.moduleNames do
    if (← packages.findModuleWithExt "olean" name).isSome then
      imports := imports.push { module := name }
  importModules imports {}

/-- Constants that do not come from the pinned packages. -/
def builtHere (env base : Environment) : Array (Name × ConstantInfo) :=
  env.constants.map₁.fold (init := #[]) fun all name info =>
    if base.contains name then all else all.push (name, info)

/-- Lean may run one constant for another if a lemma says that they are equal.
The mark for that can be local to a file, so go by the statement. -/
def allowsSwap (info : ConstantInfo) : Bool :=
  match info.type.eq? with
  | some (_, .const .., .const ..) => true
  | _ => false

/-- What the kernel does not see and the program would run: other code in place
of a body, code that runs before `main`, and a body that takes over a symbol of
Lean's runtime. A new `partial` function is refused as well, because Lean
compiles it the first way. -/
def unproved (env : Environment) (name : Name) : List (String × Name) :=
  let mark (what : String) (code? : Option Name) := code?.toList.map (what, ·)
  mark "runs instead" (Compiler.getImplementedBy? env name) ++
  mark "is outside code" (if isExtern env name then some name else none) ++
  mark "starts with" (getInitFnNameFor? env name) ++
  mark "starts before main" (if isIOUnitInitFn env name then some name else none) ++
  mark "takes the symbol" (getExportNameFor? env name)

def run (trustedLib submittedLib : System.FilePath) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let packages ← (← searchPathRef.get).filterM fun dir => do
    return !(← (dir / "EvmCompiler").pathExists)
  let trusted ← load trustedLib packages
  let submitted ← load submittedLib packages
  let mut wrong := #[]
  let mut seen : Std.HashSet Name := {}
  for name in program :: theorems do
    let ((), state) := (compare trusted submitted `root name).run { seen, wrong }
    seen := state.seen
    wrong := state.wrong
  IO.println s!"statement and program: compared {seen.size} definitions"
  let base ← loadPackages trusted packages
  let mut lemmas := #[]
  let mut swaps := 0
  for (name, info) in builtHere submitted base do
    if allowsSwap info then lemmas := lemmas.push name
    let marks := unproved submitted name
    if marks.isEmpty then continue
    swaps := swaps + 1
    if marks != unproved trusted name then
      for (what, code) in marks do
        wrong := wrong.push s!"{name} {what} {code}, unproved and not on main"
    else
      for part in name :: (marks.map (·.2)).filter submitted.contains do
        let ((), state) := (compare trusted submitted name part).run { seen, wrong }
        seen := state.seen
        wrong := state.wrong
  IO.println s!"code: {swaps} definitions run unproved code as on main, {lemmas.size} with a proof"
  let roots := theorems ++ lemmas.toList
  let ((), reached) := (roots.forM (reach submitted)).run {}
  let mut own : Std.HashMap Name ConstantInfo := {}
  for (name, info) in reached do
    if let .axiomInfo _ := info then
      unless allowedAxioms.contains name do
        wrong := wrong.push s!"the proof uses the axiom {name}"
    match base.find? name with
    | none => own := own.insert name info
    | some ours =>
        if ours.type != info.type then
          wrong := wrong.push s!"{name} is not the one in the packages"
  IO.println s!"proof: checking {own.size} definitions and lemmas"
  (← IO.getStdout).flush
  match ((roots.forM (check own)).run { env := base.toKernelEnv }) with
  | .ok _ => pure ()
  | .error problem => wrong := wrong.push problem
  if wrong.isEmpty then
    IO.println "PASS: the submission proves our statement"
    return 0
  for line in wrong do IO.println s!"  {line}"
  IO.println s!"FAIL: {wrong.size} problems"
  return 1

end CheckStatement

def main : List String → IO UInt32
  | [trusted, submitted] => CheckStatement.run trusted submitted
  | _ => do
      IO.eprintln "usage: check_statement.lean TRUSTED SUBMITTED"
      return 2
