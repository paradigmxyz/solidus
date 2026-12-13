import EvmCompiler.TypedCfg.ShuffleCanonChain

/-!
# Demand-driven virtual-stack canonicalisation

This pass removes redundant stack transport across lowering-order-adjacent,
single-predecessor jump chains.  It symbolically names each stack value, keeps
the source and candidate layouts separately, and materialises shuffles only
when a primitive needs its operands or when the chain must resynchronise.

The transform is deliberately fail-closed:

* only closed `PrimOp.continuingStep?` primitives are admitted (`MSIZE` is
  excluded because its interaction semantics is resource-observing);
* every emitted `DUP`/`SWAP` is checked against the EVM top-16 window;
* every rewritten block body is checked by `Block.bodyType?`;
* only lowering-order-adjacent jump successors with reference count one are
  allowed to carry a non-canonical intermediate layout;
* a chain fires only when aggregate runtime instruction count decreases.

Primitives remain in their original blocks.  Only stack shuffles and
zero-width typing annotations move or disappear, which keeps CFG steps and
interaction timing aligned with the source program.
-/

namespace EvmCompiler
namespace TypedCfg
namespace VirtualStack

open Peephole (refCount)

abbrev Atom := Nat

def atomRangeFrom : Nat → Nat → List Atom
  | _, 0 => []
  | start, count + 1 => start :: atomRangeFrom (start + 1) count

def findAtomFrom (atom : Atom) : Nat → List Atom → Option Nat
  | _, [] => none
  | offset, head :: tail =>
      if head = atom then some offset
      else findAtomFrom atom (offset + 1) tail

def applySwap (depth : Nat) (stack : List Atom) : List Atom :=
  ShuffleCanon.applySwap (depth + 1) stack

structure CodeState where
  code : List Instr := []
  stack : List Atom := []
  deriving Repr

def emitSwap (depth : Nat) (state : CodeState) : Option CodeState :=
  if depth < 16 ∧ depth + 1 < state.stack.length then
    some
      { code := state.code ++ [.swap depth]
        stack := applySwap depth state.stack }
  else
    none

def emitPop (state : CodeState) : Option CodeState :=
  match state.stack with
  | [] => none
  | _ :: rest =>
      some { code := state.code ++ [.pop], stack := rest }

def emitDup (depth : Nat) (state : CodeState) : Option CodeState := do
  if depth < 16 then pure () else none
  let atom ← state.stack[depth]?
  some
    { code := state.code ++ [.dup depth]
      stack := atom :: state.stack }

def rotateAtomToTop : Nat → CodeState → Option CodeState
  | 0, state => some state
  | depth + 1, state => do
      let state ← rotateAtomToTop depth state
      emitSwap depth state

def placeAtom (atom : Atom) (prepared : Nat)
    (neededBelow : List Atom) (state : CodeState) : Option CodeState := do
  let base := state.stack.drop prepared
  let localDepth ← findAtomFrom atom 0 base
  let depth := prepared + localDepth
  if base.count atom ≤ neededBelow.count atom then
    emitDup depth state
  else if depth = prepared then
    rotateAtomToTop depth state
  else
    -- Preserve only the already prepared prefix.  Unprepared survivors may
    -- be permuted freely: the trace certificate checks the eventual layout.
    let state ← rotateAtomToTop prepared state
    emitSwap (depth - 1) state

def prepareRev : List Atom → Nat → List Atom → CodeState →
    Option CodeState
  | [], _, _, state => some state
  | atom :: rest, prepared, surviving, state => do
      let state ← placeAtom atom prepared (surviving ++ rest) state
      prepareRev rest (prepared + 1) surviving state

def coversAtoms (needed available : List Atom) : Bool :=
  needed.all fun atom =>
    decide (needed.count atom ≤ available.count atom)

def prepareOperands (operands surviving : List Atom)
    (state : CodeState) : Option CodeState := do
  if state.stack.take operands.length = operands &&
      coversAtoms surviving (state.stack.drop operands.length) then
    some state
  else
    let prepared ← prepareRev operands.reverse 0 surviving state
    if prepared.stack.take operands.length = operands then
      some prepared
    else
      none

def findExtra (desired : List Atom) : Nat → List Atom → Option Nat
  | _, [] => none
  | index, atom :: rest =>
      if desired.count atom < (atom :: rest).count atom then
        some index
      else
        findExtra desired (index + 1) rest

partial def deleteExtras (desired : List Atom)
    (state : CodeState) : Option CodeState := do
  match findExtra desired 0 state.stack with
  | none => some state
  | some 0 =>
      deleteExtras desired (← emitPop state)
  | some (depth + 1) =>
      let state ← emitSwap depth state
      deleteExtras desired (← emitPop state)

partial def copyMissing (desired : List Atom) (state : CodeState) : Option CodeState := do
  match desired.find? (fun atom => state.stack.count atom < desired.count atom) with
  | none => some state
  | some atom =>
      let depth ← findAtomFrom atom 0 state.stack
      copyMissing desired (← emitDup depth state)

def swapPosition (position : Nat) (state : CodeState) : Option CodeState :=
  if position = 0 then some state else emitSwap (position - 1) state

/-- Fix slots from bottom to top, using at most two swaps for each slot. -/
def reconcileSlots (desired : List Atom) : Nat → CodeState → Option CodeState
  | 0, state => some state
  | count + 1, state => do
      let atom ← desired[count]?
      if state.stack[count]? = some atom then
        reconcileSlots desired count state
      else
        let position ← findAtomFrom atom 0 (state.stack.take (count + 1))
        let state ← swapPosition position state
        let state ← swapPosition count state
        reconcileSlots desired count state

def reconcile (desired : List Atom)
    (state : CodeState) : Option CodeState := do
  if state.stack = desired then
    some state
  else
    let state ← deleteExtras desired state
    let rotated := do
      let result ← prepareRev desired.reverse 0 [] state
      if result.stack = desired then some result else none
    let sorted := do
      let result ← copyMissing desired state
      let result ← reconcileSlots desired desired.length result
      if result.stack = desired then some result else none
    match rotated, sorted with
    | some a, some b => if b.code.length < a.code.length then some b else some a
    | none, other => other
    | other, none => other

structure State where
  source : List Atom
  target : CodeState
  nextAtom : Nat
  deriving Repr

structure SourceState where
  stack : List Atom
  nextAtom : Nat
  deriving Repr

def sourceSwap? (depth : Nat) (stack : List Atom) :
    Option (List Atom) :=
  if depth < 16 ∧ depth + 1 < stack.length then
    some (applySwap depth stack)
  else
    none

def sourceDup? (depth : Nat) (stack : List Atom) :
    Option (List Atom) := do
  if depth < 16 then pure () else none
  let atom ← stack[depth]?
  some (atom :: stack)

def primAllowed (op : Assembly.PrimOp) : Bool :=
  match op with
  | .msize | .returndatacopy | .sstore | .tstore
  | .log0 | .log1 | .log2 | .log3 | .log4 | .invalid =>
      false
  | _ =>
      op.continuingStep?.isSome

def sourceStep (instr : Instr) (state : SourceState) :
    Option SourceState :=
  match instr with
  | .swap depth => do
      let stack ← sourceSwap? depth state.stack
      some { state with stack }
  | .dup depth => do
      let stack ← sourceDup? depth state.stack
      some { state with stack }
  | .pop =>
      match state.stack with
      | [] => none
      | _ :: stack => some { state with stack }
  | .push _ | .returnToken _ =>
      some
        { stack := state.nextAtom :: state.stack
          nextAtom := state.nextAtom + 1 }
  | .prim op => do
      let (inputs, outputs) ← op.stackArity?
      if inputs ≤ state.stack.length then pure () else none
      let outputAtoms := atomRangeFrom state.nextAtom outputs
      some
        { stack := outputAtoms ++ state.stack.drop inputs
          nextAtom := state.nextAtom + outputs }
  | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ =>
      some state
  | .unwind _ => none

inductive Event where
  | push (value : Word) (atom : Atom)
  | returnToken (value : Word) (atom : Atom)
  | prim (op : Assembly.PrimOp)
      (operands outputs : List Atom)
  deriving DecidableEq, Repr

/--
The deliberately narrow set of commutative binary primitives admitted by the
virtual-stack trace certificate. Keeping this list explicit makes the
certificate fail closed for every other primitive.
-/
def traceCommutative? : Assembly.PrimOp → Bool
  | .add | .and | .or | .mul | .xor | .eq => true
  | _ => false

/--
Canonicalise only the operand identities recorded for the explicitly admitted
commutative primitives. Runtime stack order remains untouched. Exact event-list
equality can therefore certify a commuted ADD/AND/OR while continuing to require
ordered operands for every other primitive.
-/
def traceOperands (op : Assembly.PrimOp)
    (operands : List Atom) : List Atom :=
  if traceCommutative? op then
    operands.mergeSort (· ≤ ·)
  else
    operands

structure TraceState where
  stack : List Atom
  nextAtom : Nat
  events : List Event := []
  deriving DecidableEq, Repr

def traceStep (instr : Instr) (state : TraceState) :
    Option TraceState :=
  match instr with
  | .swap depth => do
      let stack ← sourceSwap? depth state.stack
      some { state with stack }
  | .dup depth => do
      let stack ← sourceDup? depth state.stack
      some { state with stack }
  | .pop =>
      match state.stack with
      | [] => none
      | _ :: stack => some { state with stack }
  | .push value =>
      let atom := state.nextAtom
      some
        { stack := atom :: state.stack
          nextAtom := atom + 1
          events := state.events ++ [.push value atom] }
  | .returnToken value =>
      let atom := state.nextAtom
      some
        { stack := atom :: state.stack
          nextAtom := atom + 1
          events := state.events ++ [.returnToken value atom] }
  | .prim op => do
      if primAllowed op then pure () else none
      let (inputs, outputs) ← op.stackArity?
      if inputs ≤ state.stack.length then pure () else none
      let operands := state.stack.take inputs
      let outputAtoms := atomRangeFrom state.nextAtom outputs
      some
        { stack := outputAtoms ++ state.stack.drop inputs
          nextAtom := state.nextAtom + outputs
          events := state.events ++
            [.prim op (traceOperands op operands) outputAtoms] }
  | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ =>
      some state
  | .unwind _ => none

def traceBody : List Instr → TraceState → Option TraceState
  | [], state => some state
  | instr :: rest, state => do
      traceBody rest (← traceStep instr state)

partial def futureNeeds : List Instr → SourceState →
    Option (List Atom)
  | [], state => some state.stack.eraseDups
  | instr :: rest, state => do
      let operands :=
        match instr with
        | .prim op =>
            match op.stackArity? with
            | some (inputs, _) => state.stack.take inputs
            | none => []
        | _ => []
      let after ← sourceStep instr state
      let later ← futureNeeds rest after
      some (operands ++ later).eraseDups

/-- Discard a dead top value immediately, before it obstructs operand access. -/
partial def dropDeadTop (needed : List Atom) (state : CodeState) : Option CodeState :=
  match state.stack with
  | [] => some state
  | atom :: _ =>
      if needed.contains atom then some state
      else do dropDeadTop needed (← emitPop state)

/-- Select the shorter of the two certified operand orders. -/
def preparePrimOperands (op : Assembly.PrimOp)
    (operands surviving : List Atom) (state : CodeState) : Option CodeState :=
  let normal := prepareOperands operands surviving state
  if traceCommutative? op then
    let reversed := prepareOperands operands.reverse surviving state
    match normal, reversed with
    | some a, some b => if b.code.length < a.code.length then some b else some a
    | none, other => other
    | other, none => other
  else normal

def translateInstr (instr : Instr) (futureNeeded : List Atom)
    (state : State) : Option State :=
  match instr with
  | .swap depth => do
      let source ← sourceSwap? depth state.source
      some { state with source }
  | .dup depth => do
      let source ← sourceDup? depth state.source
      some { state with source }
  | .pop =>
      match state.source with
      | [] => none
      | _ :: source => some { state with source }
  | .push _ | .returnToken _ => do
      let atom := state.nextAtom
      let target ← dropDeadTop futureNeeded state.target
      some
        { source := atom :: state.source
          target :=
            { code := target.code ++ [instr]
              stack := atom :: target.stack }
          nextAtom := atom + 1 }
  | .prim op => do
      if primAllowed op then pure () else none
      let (inputs, outputs) ← op.stackArity?
      if inputs ≤ state.source.length then pure () else none
      let operands := state.source.take inputs
      let sourceTail := state.source.drop inputs
      let surviving :=
        sourceTail.filter (fun atom => futureNeeded.contains atom)
          |>.eraseDups
      let target ← dropDeadTop (operands ++ surviving) state.target
      let target ← preparePrimOperands op operands surviving target
      let outputAtoms := atomRangeFrom state.nextAtom outputs
      some
        { source := outputAtoms ++ sourceTail
          target :=
            { code := target.code ++ [instr]
              stack := outputAtoms ++ target.stack.drop inputs }
          nextAtom := state.nextAtom + outputs }
  | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ =>
      some state
  | .unwind _ => none

def translateChunk : List Instr → List Instr → State → Option State
  | [], _, state => some state
  | instr :: rest, future, state => do
      let afterSource ←
        sourceStep instr
          { stack := state.source, nextAtom := state.nextAtom }
      let needed ← futureNeeds (rest ++ future) afterSource
      translateChunk rest future
        (← translateInstr instr needed state)

def runtimeInstrCost : Instr → Nat
  | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ => 0
  | .unwind target => target.length
  | _ => 1

def runtimeBodyCost (body : List Instr) : Nat :=
  body.foldl (fun total instr => total + runtimeInstrCost instr) 0

def estInstrBytes : Instr → Nat
  | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ => 0
  | .unwind target => target.length
  | .push _ => 2
  | _ => 1

def estBodyBytes (body : List Instr) : Nat :=
  body.foldl (fun total instr => total + estInstrBytes instr) 0

def blocksBetter (cand ref : List Block) : Bool :=
  let cCost := runtimeBodyCost (cand.flatMap Block.body)
  let rCost := runtimeBodyCost (ref.flatMap Block.body)
  let cBytes := estBodyBytes (cand.flatMap Block.body)
  let rBytes := estBodyBytes (ref.flatMap Block.body)
  decide (cCost < rCost ∨ (cCost = rCost ∧ cBytes < rBytes))

def chainStep (program : Program) (left right : Block) : Bool :=
  decide
    (left.term = .jump right.label ∧
      refCount program right.label = 1 ∧
      right.label ≠ program.entry)

def growChain (program : Program) : Block → List Block → List Block
  | block, [] => [block]
  | block, next :: rest =>
      if chainStep program block next then
        block :: growChain program next rest
      else
        [block]

partial def distribute? : List Block → Shape → State →
    Option (List Block)
  | [], _, _ => some []
  | [block], input, state => do
      if state.target.code.isEmpty then pure () else none
      let after ← translateChunk block.body [] state
      let target ← reconcile after.source after.target
      let body := target.code ++ [.relabel block.output]
      if Block.bodyType? body input = some block.output then
        pure ()
      else
        none
      some [{ block with input, body }]
  | block :: next :: rest, input, state => do
      if state.target.code.isEmpty then pure () else none
      let future := (next :: rest).flatMap Block.body
      let after ← translateChunk block.body future state
      let body := after.target.code
      let output ← Block.bodyType? body input
      if after.source.length = block.output.length then pure () else none
      if after.target.stack.length = output.length then pure () else none
      let tailState :=
        { after with target := { after.target with code := [] } }
      let tail ← distribute? (next :: rest) output tailState
      some ({ block with input, body, output } :: tail)

def candidateCore? (chain : List Block) : Option (List Block) := do
  let head ← chain.head?
  let atoms := List.range head.input.length
  distribute? chain head.input
    { source := atoms
      target := { stack := atoms }
      nextAtom := atoms.length }


namespace Legacy

def placeAtom (atom : Atom) (prepared : Nat)
    (neededBelow : List Atom) (state : CodeState) : Option CodeState := do
  let base := state.stack.drop prepared
  let localDepth ← findAtomFrom atom 0 base
  let depth := prepared + localDepth
  if base.count atom ≤ neededBelow.count atom then
    emitDup depth state
  else
    rotateAtomToTop depth state

def prepareRev : List Atom → Nat → List Atom → CodeState →
    Option CodeState
  | [], _, _, state => some state
  | atom :: rest, prepared, surviving, state => do
      let state ← placeAtom atom prepared (surviving ++ rest) state
      prepareRev rest (prepared + 1) surviving state

def prepareOperands (operands surviving : List Atom)
    (state : CodeState) : Option CodeState := do
  if state.stack.take operands.length = operands &&
      coversAtoms surviving (state.stack.drop operands.length) then
    some state
  else
    let prepared ← prepareRev operands.reverse 0 surviving state
    if prepared.stack.take operands.length = operands then
      some prepared
    else
      none

def reconcile (desired : List Atom)
    (state : CodeState) : Option CodeState := do
  if state.stack = desired then
    some state
  else
    let state ← deleteExtras desired state
    let state ← prepareRev desired.reverse 0 [] state
    if state.stack = desired then some state else none

def translateInstr (instr : Instr) (futureNeeded : List Atom)
    (state : State) : Option State :=
  match instr with
  | .swap depth => do
      let source ← sourceSwap? depth state.source
      some { state with source }
  | .dup depth => do
      let source ← sourceDup? depth state.source
      some { state with source }
  | .pop =>
      match state.source with
      | [] => none
      | _ :: source => some { state with source }
  | .push _ | .returnToken _ =>
      let atom := state.nextAtom
      some
        { source := atom :: state.source
          target :=
            { code := state.target.code ++ [instr]
              stack := atom :: state.target.stack }
          nextAtom := atom + 1 }
  | .prim op => do
      if primAllowed op then pure () else none
      let (inputs, outputs) ← op.stackArity?
      if inputs ≤ state.source.length then pure () else none
      let operands := state.source.take inputs
      let sourceTail := state.source.drop inputs
      let surviving :=
        sourceTail.filter (fun atom => futureNeeded.contains atom)
          |>.eraseDups
      let target ← prepareOperands operands surviving state.target
      let outputAtoms := atomRangeFrom state.nextAtom outputs
      some
        { source := outputAtoms ++ sourceTail
          target :=
            { code := target.code ++ [instr]
              stack := outputAtoms ++ target.stack.drop inputs }
          nextAtom := state.nextAtom + outputs }
  | .bindLocals _ _ | .bindScratch _ _ _ | .relabel _ =>
      some state
  | .unwind _ => none

def translateChunk : List Instr → List Instr → State → Option State
  | [], _, state => some state
  | instr :: rest, future, state => do
      let afterSource ←
        sourceStep instr
          { stack := state.source, nextAtom := state.nextAtom }
      let needed ← futureNeeds (rest ++ future) afterSource
      translateChunk rest future
        (← translateInstr instr needed state)

partial def distribute? : List Block → Shape → State →
    Option (List Block)
  | [], _, _ => some []
  | [block], input, state => do
      if state.target.code.isEmpty then pure () else none
      let after ← translateChunk block.body [] state
      let target ← reconcile after.source after.target
      let body := target.code ++ [.relabel block.output]
      if Block.bodyType? body input = some block.output then
        pure ()
      else
        none
      some [{ block with input, body }]
  | block :: next :: rest, input, state => do
      if state.target.code.isEmpty then pure () else none
      let future := (next :: rest).flatMap Block.body
      let after ← translateChunk block.body future state
      let body := after.target.code
      let output ← Block.bodyType? body input
      if after.source.length = block.output.length then pure () else none
      if after.target.stack.length = output.length then pure () else none
      let tailState :=
        { after with target := { after.target with code := [] } }
      let tail ← distribute? (next :: rest) output tailState
      some ({ block with input, body, output } :: tail)

def candidateCore? (chain : List Block) : Option (List Block) := do
  let head ← chain.head?
  let atoms := List.range head.input.length
  distribute? chain head.input
    { source := atoms
      target := { stack := atoms }
      nextAtom := atoms.length }

end Legacy

structure BlockTrace where
  label : Label
  sourceInput : List Atom
  targetInput : List Atom
  sourceOutput : List Atom
  targetOutput : List Atom
  nextAtomIn : Nat
  nextAtomOut : Nat
  events : List Event
  deriving DecidableEq, Repr

structure TracePair where
  source : List Atom
  target : List Atom
  nextAtom : Nat
  deriving DecidableEq, Repr

def certifyBlocks? : List Block → List Block → TracePair →
    Option (List BlockTrace × TracePair)
  | [], [], state => some ([], state)
  | source :: sourceRest, target :: targetRest, state => do
      if source.label = target.label ∧ source.term = target.term then
        pure ()
      else
        none
      let sourceAfter ←
        traceBody source.body
          { stack := state.source, nextAtom := state.nextAtom }
      let targetAfter ←
        traceBody target.body
          { stack := state.target, nextAtom := state.nextAtom }
      if sourceAfter.events = targetAfter.events ∧
          sourceAfter.nextAtom = targetAfter.nextAtom then
        pure ()
      else
        none
      let blockTrace : BlockTrace :=
        { label := source.label
          sourceInput := state.source
          targetInput := state.target
          sourceOutput := sourceAfter.stack
          targetOutput := targetAfter.stack
          nextAtomIn := state.nextAtom
          nextAtomOut := sourceAfter.nextAtom
          events := sourceAfter.events }
      let (tail, final) ←
        certifyBlocks? sourceRest targetRest
          { source := sourceAfter.stack
            target := targetAfter.stack
            nextAtom := sourceAfter.nextAtom }
      some (blockTrace :: tail, final)
  | _, _, _ => none

structure Certificate where
  blocks : List BlockTrace
  final : TracePair
  deriving DecidableEq, Repr

def certify? (source target : List Block) : Option Certificate := do
  let head ← source.head?
  let atoms := List.range head.input.length
  let (blocks, final) ←
    certifyBlocks? source target
      { source := atoms, target := atoms, nextAtom := atoms.length }
  if final.source = final.target then pure () else none
  some { blocks, final }

/--
Erase residual stack-shuffle identities produced by virtual-stack generation.
Because `.dup`, `.swap`, and `.pop` emit no trace events, every rewrite here is
independently re-checked by `Block.bodyType?` and `certify?`.
-/
def cleanupShuffleTail : List Instr → List Instr
  | [] => []
  | instr :: rest =>
      match instr, cleanupShuffleTail rest with
      | .dup _, .pop :: rest' => rest'
      | .swap d, .swap d' :: rest' =>
          if d = d' then rest' else .swap d :: .swap d' :: rest'
      | .dup 0, .swap 0 :: rest' => .dup 0 :: rest'
      | .swap 0, .prim op :: rest' =>
          if traceCommutative? op then
            .prim op :: rest'
          else
            .swap 0 :: .prim op :: rest'
      | instr', tail => instr' :: tail

def cleanupObservedCommBodyPR29 : List Instr → List Instr
  | .swap 0 :: .prim op :: rest =>
      if traceCommutative? op then
        .prim op :: cleanupObservedCommBodyPR29 rest
      else
        .swap 0 :: cleanupObservedCommBodyPR29 (.prim op :: rest)
  | instr :: rest => instr :: cleanupObservedCommBodyPR29 rest
  | [] => []

def cleanupObservedCommBody (body : List Instr) : List Instr :=
  cleanupShuffleTail (ShuffleCanon.canonBody (cleanupShuffleTail body))

/--
Fail closed on typing: a changed body is retained only when it computes the
block's exact original output shape from the exact original input shape.
-/
def cleanupObservedCommBlockMode? (useOpt : Bool) (block : Block) : Option Block := do
  let body :=
    if useOpt then cleanupObservedCommBody block.body
    else cleanupObservedCommBodyPR29 block.body
  if body = block.body then
    some block
  else if Block.bodyType? body block.input = some block.output then
    some { block with body }
  else
    none

def cleanupObservedCommBlocksMode? (useOpt : Bool) :
    List Block → Option (List Block)
  | [] => some []
  | block :: rest => do
      let block ← cleanupObservedCommBlockMode? useOpt block
      let rest ← cleanupObservedCommBlocksMode? useOpt rest
      some (block :: rest)

def cleanupObservedCommBlock? (block : Block) : Option Block :=
  cleanupObservedCommBlockMode? true block

def cleanupObservedCommBlocks? (blocks : List Block) : Option (List Block) :=
  cleanupObservedCommBlocksMode? true blocks

namespace EagerBoundary

partial def distribute? : List Block → Shape → State →
    Option (List Block)
  | [], _, _ => some []
  | [block], input, state => do
      if state.target.code.isEmpty then pure () else none
      let after ← translateChunk block.body [] state
      let target ← reconcile after.source after.target
      let body := target.code ++ [.relabel block.output]
      if Block.bodyType? body input = some block.output then
        pure ()
      else
        none
      some [{ block with input, body }]
  | block :: next :: rest, input, state => do
      if state.target.code.isEmpty then pure () else none
      let future := (next :: rest).flatMap Block.body
      let after ← translateChunk block.body future state
      let afterSourceState : SourceState :=
        { stack := after.source, nextAtom := after.nextAtom }
      let neededAtSeam ← futureNeeds future afterSourceState
      let droppedTarget ← dropDeadTop neededAtSeam after.target
      let body := droppedTarget.code
      let output ← Block.bodyType? body input
      if after.source.length = block.output.length then pure () else none
      if droppedTarget.stack.length = output.length then pure () else none
      let tailState :=
        { after with target := { droppedTarget with code := [] } }
      let tail ← distribute? (next :: rest) output tailState
      some ({ block with input, body, output } :: tail)

def candidateCore? (chain : List Block) : Option (List Block) := do
  let head ← chain.head?
  let atoms := List.range head.input.length
  distribute? chain head.input
    { source := atoms
      target := { stack := atoms }
      nextAtom := atoms.length }

end EagerBoundary

def pickBestCandidate : Option (List Block) → Option (List Block) → Option (List Block)
  | some a, some b => if blocksBetter b a then some b else some a
  | none, other => other
  | other, none => other

def candidateMode? (useOpt : Bool) (source : List Block) : Option (List Block) :=
  if useOpt then
    let modern := do
      let candidate ← candidateCore? source
      let candidate ← cleanupObservedCommBlocks? candidate
      let _ ← certify? source candidate
      some candidate
    let eager :=
      if source.length > 1 then
        do
          let candidate ← EagerBoundary.candidateCore? source
          let candidate ← cleanupObservedCommBlocks? candidate
          let _ ← certify? source candidate
          some candidate
      else
        none
    let legacy := do
      let candidate ← Legacy.candidateCore? source
      let candidate ← cleanupObservedCommBlocks? candidate
      let _ ← certify? source candidate
      some candidate
    pickBestCandidate (pickBestCandidate modern eager) legacy
  else
    let modern := do
      let candidate ← candidateCore? source
      let _ ← certify? source candidate
      some candidate
    let legacy := do
      let candidate ← Legacy.candidateCore? source
      let _ ← certify? source candidate
      some candidate
    match modern, legacy with
    | some a, some b =>
        if runtimeBodyCost (b.flatMap Block.body) < runtimeBodyCost (a.flatMap Block.body)
          then some b else some a
    | none, other => other
    | other, none => other

def candidate? (source : List Block) : Option (List Block) :=
  candidateMode? true source

def blocksCost (blocks : List Block) : Nat :=
  runtimeBodyCost (blocks.flatMap Block.body)

/-!
The virtual scheduler can leave a transport identity split exactly across its
one pending block boundary:

* `DUPn | POP`;
* `DUPn | SWAPn POP`.

Both sequences restore the stack at the right block's exit.  Removing them
inside either block would require moving an instruction across a control-flow
edge, so the ordinary block-local peephole pass cannot see them.

`cleanupBoundaryOnce?` is deliberately structural and fail-closed.  It only
edits a literal tail/head match, re-runs the block type checker on both edited
bodies, and requires the right output shape to remain exact.  The production
pair constructor subsequently replays the independent event/atom trace
certificate over the cleaned pair as a second semantic check.
-/
def splitLastRuntimeRev? :
    List Instr → List Instr →
      Option (List Instr × Instr × List Instr)
  | [], _ => none
  | instr :: rest, suffix =>
      if runtimeInstrCost instr = 0 then
        splitLastRuntimeRev? rest (instr :: suffix)
      else
        some (rest.reverse, instr, suffix)

def splitLastRuntime? (body : List Instr) :
    Option (List Instr × Instr × List Instr) :=
  splitLastRuntimeRev? body.reverse []

def splitFirstRuntime? :
    List Instr → Option (List Instr × Instr × List Instr)
  | [] => none
  | instr :: rest =>
      if runtimeInstrCost instr = 0 then
        match splitFirstRuntime? rest with
        | none => none
        | some (metadata, runtime, suffix) =>
            some (instr :: metadata, runtime, suffix)
      else
        some ([], instr, rest)

def typedBoundaryCandidate? (left right : Block)
    (leftBody rightBody : List Instr) : Option (Block × Block) :=
  match Block.bodyType? leftBody left.input with
  | none => none
  | some middle =>
      match Block.bodyType? rightBody middle with
      | none => none
      | some output =>
          if output = right.output then
            some
              ( { left with body := leftBody, output := middle }
              , { right with
                  input := middle
                  body := rightBody
                  output := output } )
          else
            none

def cleanupDropBoundaryOnce? (left right : Block) :
    Option (Block × Block) := do
  let (leftBeforePop, leftRuntime, leftSuffix) ←
    splitLastRuntime? left.body
  if leftRuntime = .pop then pure () else none
  let (leftPrefix, leftSwap, leftMiddle) ←
    splitLastRuntime? leftBeforePop
  if leftSwap = .swap 0 then pure () else none
  let (rightPrefix, rightRuntime, rightRest) ←
    splitFirstRuntime? right.body
  match rightRuntime with
  | .pop =>
      typedBoundaryCandidate? left right
        (leftPrefix ++ leftMiddle ++ .pop :: leftSuffix)
        right.body
  | .swap depth =>
      let (rightMiddle, rightSecond, rightSuffix) ←
        splitFirstRuntime? rightRest
      if rightSecond = .pop then
        typedBoundaryCandidate? left right
          (leftPrefix ++ .swap (depth + 1) :: leftMiddle ++
            .pop :: leftSuffix)
          (rightPrefix ++ rightMiddle ++ .pop :: rightSuffix)
      else
        none
  | _ => none

def cleanupTransportBoundaryOnceMode? (useOpt : Bool) (left right : Block) :
    Option (Block × Block) := do
  let (leftPrefix, leftRuntime, leftSuffix) ←
    splitLastRuntime? left.body
  match leftRuntime with
  | .dup leftDepth =>
      let leftBody := leftPrefix
      let (rightPrefix, rightRuntime, rightRest) ←
        splitFirstRuntime? right.body
      match rightRuntime with
      | .pop =>
          typedBoundaryCandidate? left right
            leftBody rightRest
      | .swap rightDepth =>
          if leftDepth = rightDepth then
            let (middleMeta, secondRuntime, rightSuffix) ←
              splitFirstRuntime? rightRest
            match secondRuntime with
            | .pop =>
                typedBoundaryCandidate? left right leftBody
                  rightSuffix
            | _ => none
          else
            none
      | _ => none
  | .swap 0 =>
      if !useOpt then
        none
      else do
        let (_rightPrefix, rightRuntime, rightRest) ←
          splitFirstRuntime? right.body
        match rightRuntime with
        | .swap 0 =>
            typedBoundaryCandidate? left right leftPrefix rightRest
        | .prim op =>
            if traceCommutative? op then
              typedBoundaryCandidate? left right leftPrefix right.body
            else
              none
        | _ => none
  | _ => none

def cleanupBoundaryOnceMode? (useOpt : Bool) (left right : Block) : Option (Block × Block) :=
  match cleanupDropBoundaryOnce? left right with
  | some cleaned => some cleaned
  | none => cleanupTransportBoundaryOnceMode? useOpt left right

def cleanupBoundaryMode (useOpt : Bool) : Nat → Block → Block → Block × Block
  | 0, left, right => (left, right)
  | fuel + 1, left, right =>
      match cleanupBoundaryOnceMode? useOpt left right with
      | none => (left, right)
      | some (cleanLeft, cleanRight) =>
          cleanupBoundaryMode useOpt fuel cleanLeft cleanRight

def cleanupPairCandidateMode? (useOpt : Bool) (source : List Block) : Option (List Block) :=
  match source with
  | [left, right] =>
      let (cleanLeft, cleanRight) :=
        cleanupBoundaryMode useOpt left.body.length left right
      let candidate := [cleanLeft, cleanRight]
      if blocksCost candidate < blocksCost source then
        some candidate
      else
        none
  | _ => none

def hasRuntimeEvent (block : Block) : Bool :=
  block.body.any fun instr =>
    match instr with
    | .dup _ | .push _ | .returnToken _ | .prim _ | .pop => true
    | _ => false

def cleanupCandidateMode? (useOpt : Bool) (source : List Block) : Option (List Block) := do
  let candidate ← cleanupPairCandidateMode? useOpt source
  let _ ← certify? source candidate
  some candidate

def pairCandidateCoreMode? (useOpt : Bool) (source : List Block) : Option (List Block) :=
  let scheduled :=
    match source.head? with
    | some left =>
        if hasRuntimeEvent left then
          candidateMode? useOpt source
        else
          none
    | none => none
  match cleanupCandidateMode? useOpt source, scheduled with
  | some cleaned, some scheduled =>
      -- Preserve the established scheduler on exact cost ties.
      if blocksCost scheduled ≤ blocksCost cleaned then
        some scheduled
      else
        some cleaned
  | some cleaned, none => some cleaned
  | none, some scheduled => some scheduled
  | none, none => none

def pairCandidateMode? (useOpt : Bool) (source : List Block) : Option (List Block) := do
  let candidate ← pairCandidateCoreMode? useOpt source
  cleanupObservedCommBlocksMode? useOpt candidate

def pairCandidate? (source : List Block) : Option (List Block) :=
  pairCandidateMode? true source

def pairEligible (left right : Block) : Bool :=
  hasRuntimeEvent left

/-!
The production transform deliberately uses pairs rather than arbitrary-length
chains.  Measurements retain most of the distributed win, while the semantic
invariant has exactly one pending boundary: the left block creates it and the
right block must discharge it.

The full source, target, and independently checked trace certificate are kept
in the edit witness.  They are proof data only; `applyEdit` projects the target
block fields used by compilation.
-/
structure PairChoice where
  sourceLeft : Block
  sourceRight : Block
  targetLeft : Block
  targetRight : Block
  certificate : Certificate
  savings : Nat
  deriving Repr

def pairChoiceMode? (useOpt : Bool) (program : Program) (left right : Block) :
    Option PairChoice := do
  if pairEligible left right then pure () else none
  if chainStep program left right then pure () else none
  let candidate ← pairCandidateMode? useOpt [left, right]
  let certificate ← certify? [left, right] candidate
  match candidate with
  | [targetLeft, targetRight] =>
      if targetLeft.input = left.input ∧
          targetLeft.output = targetRight.input ∧
          targetRight.output = right.output then
        pure ()
      else
        none
      let oldCost := blocksCost [left, right]
      let newCost := blocksCost [targetLeft, targetRight]
      if newCost < oldCost then
        some
          { sourceLeft := left
            sourceRight := right
            targetLeft
            targetRight
            certificate
            savings := oldCost - newCost }
      else
        none
  | _ => none

def pairChoice? (program : Program) (left right : Block) :
    Option PairChoice :=
  pairChoiceMode? true program left right

inductive Edit where
  | left (choice : PairChoice)
  | right (choice : PairChoice)
  deriving Repr

def PairChoice.edits (choice : PairChoice) : List (Label × Edit) :=
  [ (choice.sourceLeft.label, .left choice)
  , (choice.sourceRight.label, .right choice) ]

def scanEditsMode (useOpt : Bool) (program : Program) : Nat → List Block →
    List (Label × Edit)
  | 0, _ | _, [] | _, [_] => []
  | fuel + 1, left :: right :: rest =>
      match pairChoiceMode? useOpt program left right with
      | some choice =>
          choice.edits ++
            scanEditsMode useOpt program fuel rest
      | none =>
          scanEditsMode useOpt program fuel (right :: rest)

def scanEdits (program : Program) : Nat → List Block → List (Label × Edit) :=
  scanEditsMode true program

def editTableMode (useOpt : Bool) (program : Program) : List (Label × Edit) :=
  match program.blocksInLoweringOrder? with
  | none => []
  | some ordered =>
      scanEditsMode useOpt program program.blocks.length ordered

def editTable (program : Program) : List (Label × Edit) :=
  editTableMode true program

def applyEdit (edits : List (Label × Edit)) (block : Block) : Block :=
  match edits.lookup block.label with
  | none => block
  | some (.left choice) =>
      { block with
        input := choice.targetLeft.input
        body := choice.targetLeft.body
        output := choice.targetLeft.output }
  | some (.right choice) =>
      { block with
        input := choice.targetRight.input
        body := choice.targetRight.body
        output := choice.targetRight.output }

def canonProgramOnceMode (useOpt : Bool) (program : Program) : Program :=
  let edits := editTableMode useOpt program
  { program with blocks := program.blocks.map (applyEdit edits) }

def canonProgramOnce (program : Program) : Program :=
  canonProgramOnceMode true program

@[simp] theorem applyEdit_label (edits : List (Label × Edit))
    (block : Block) :
    (applyEdit edits block).label = block.label := by
  unfold applyEdit
  split <;> rfl

@[simp] theorem applyEdit_term (edits : List (Label × Edit))
    (block : Block) :
    (applyEdit edits block).term = block.term := by
  unfold applyEdit
  split <;> rfl

@[simp] theorem canonProgramOnceMode_entry (useOpt : Bool) (program : Program) :
    (canonProgramOnceMode useOpt program).entry = program.entry := rfl

@[simp] theorem canonProgramOnceMode_blocks (useOpt : Bool) (program : Program) :
    (canonProgramOnceMode useOpt program).blocks =
      program.blocks.map (applyEdit (editTableMode useOpt program)) := rfl

@[simp] theorem canonProgramOnce_entry (program : Program) :
    (canonProgramOnce program).entry = program.entry := rfl

@[simp] theorem canonProgramOnce_blocks (program : Program) :
    (canonProgramOnce program).blocks =
      program.blocks.map (applyEdit (editTable program)) := rfl

theorem canonProgramOnceMode_block_labels (useOpt : Bool) (program : Program) :
    (canonProgramOnceMode useOpt program).blocks.map Block.label =
      program.blocks.map Block.label := by
  simp

theorem canonProgramOnce_block_labels (program : Program) :
    (canonProgramOnce program).blocks.map Block.label =
      program.blocks.map Block.label := by
  simp

def secondSweepEligible (program : Program) : Bool :=
  program.wellTyped? && program.programCounterIndependent?

def canonProgramMode (useOpt : Bool) (program : Program) : Program :=
  let scheduled := canonProgramOnceMode useOpt program
  { program with
    blocks :=
      if secondSweepEligible scheduled then
        (canonProgramOnceMode useOpt scheduled).blocks
      else
        scheduled.blocks }

def canonProgram (program : Program) : Program :=
  canonProgramMode true program

@[simp] theorem canonProgramMode_entry (useOpt : Bool) (program : Program) :
    (canonProgramMode useOpt program).entry = program.entry := rfl

@[simp] theorem canonProgram_entry (program : Program) :
    (canonProgram program).entry = program.entry := rfl

theorem canonProgramMode_eq_double
    {useOpt : Bool} {program : Program}
    (hEligible :
      secondSweepEligible (canonProgramOnceMode useOpt program) = true) :
    canonProgramMode useOpt program =
      canonProgramOnceMode useOpt (canonProgramOnceMode useOpt program) := by
  simp only [canonProgramMode, hEligible, if_true]
  rfl

theorem canonProgramMode_eq_once
    {useOpt : Bool} {program : Program}
    (hEligible :
      secondSweepEligible (canonProgramOnceMode useOpt program) = false) :
    canonProgramMode useOpt program = canonProgramOnceMode useOpt program := by
  simp only [canonProgramMode, hEligible, if_false]
  rfl

theorem canonProgram_eq_double
    {program : Program}
    (hEligible :
      secondSweepEligible (canonProgramOnce program) = true) :
    canonProgram program =
      canonProgramOnce (canonProgramOnce program) :=
  canonProgramMode_eq_double hEligible

theorem canonProgram_eq_once
    {program : Program}
    (hEligible :
      secondSweepEligible (canonProgramOnce program) = false) :
    canonProgram program = canonProgramOnce program :=
  canonProgramMode_eq_once hEligible

theorem canonProgramMode_block_labels (useOpt : Bool) (program : Program) :
    (canonProgramMode useOpt program).blocks.map Block.label =
      program.blocks.map Block.label := by
  by_cases hEligible :
      secondSweepEligible (canonProgramOnceMode useOpt program) = true
  · simp only [canonProgramMode, hEligible, if_true]
    rw [canonProgramOnceMode_block_labels,
      canonProgramOnceMode_block_labels]
  · have hFalse :
        secondSweepEligible (canonProgramOnceMode useOpt program) = false :=
      Bool.eq_false_of_not_eq_true hEligible
    simp only [canonProgramMode, hFalse, if_false]
    exact canonProgramOnceMode_block_labels useOpt program

theorem canonProgram_block_labels (program : Program) :
    (canonProgram program).blocks.map Block.label =
      program.blocks.map Block.label :=
  canonProgramMode_block_labels true program

end VirtualStack
end TypedCfg
end EvmCompiler
