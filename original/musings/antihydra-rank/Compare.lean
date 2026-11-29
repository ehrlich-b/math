/-
Copyright (c) 2026 Bryan Ehrlich.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Environment
import Lean.Util.ReplaceExpr

open Lean

/-- Match compiler-generated private names across the two modules. -/
private def solutionName (name : Name) : Name :=
  if privatePrefix? name == some (mkPrivateNameCore `Challenge .anonymous) then
    mkPrivateNameCore `Solution (privateToUserName name)
  else
    name

private def sameExpr (challengeParams solutionParams : List Name) (challenge solution : Expr) :
    Bool :=
  let levels := challengeParams.zipIdx.map fun (_, i) => Level.param (.num .anonymous i)
  let challenge := challenge.instantiateLevelParams challengeParams levels
  let solution := solution.instantiateLevelParams solutionParams levels
  let challenge := challenge.replace fun
    | .const name levels =>
        if solutionName name == name then none else some (.const (solutionName name) levels)
    | _ => none
  challenge == solution

private def loadDecls (path : String) : IO (Std.HashMap Name ConstantInfo) := do
  let parts ← readModuleDataParts #[⟨path⟩, ⟨path ++ ".server"⟩, ⟨path ++ ".private"⟩]
  -- The private part restores bodies that the exported interface omits.
  return parts.foldl (fun decls (part, _) =>
    part.constants.foldl (fun decls info => decls.insert info.name info) decls) {}

private def compareDecl (challenge solution : ConstantInfo) : IO Unit := do
  let name := challenge.name
  let same := sameExpr challenge.levelParams solution.levelParams
  unless challenge.numLevelParams == solution.numLevelParams && same challenge.type solution.type do
    throw (IO.userError s!"Type mismatch for {name}")
  match challenge, solution with
  | .thmInfo _, .thmInfo _ => pure ()
  | .defnInfo a, .defnInfo b =>
    unless a.safety == b.safety && same a.value b.value do
      throw (IO.userError s!"Definition mismatch for {name}")
  | .inductInfo a, .inductInfo b =>
    unless a.numParams == b.numParams && a.numIndices == b.numIndices &&
        a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
        a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive do
      throw (IO.userError s!"Inductive declaration mismatch for {name}")
  | .ctorInfo a, .ctorInfo b =>
    unless a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams &&
        a.numFields == b.numFields && a.isUnsafe == b.isUnsafe do
      throw (IO.userError s!"Constructor mismatch for {name}")
  | .recInfo a, .recInfo b =>
    let sameRule (r s : RecursorRule) :=
      r.ctor == s.ctor && r.nfields == s.nfields && same r.rhs s.rhs
    unless a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
        a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.k == b.k &&
        a.isUnsafe == b.isUnsafe && a.rules.length == b.rules.length &&
        (a.rules.zip b.rules).all (fun (r, s) => sameRule r s) do
      throw (IO.userError s!"Recursor mismatch for {name}")
  | _, _ => throw (IO.userError s!"Unexpected declaration kind for {name}")

def main (args : List String) : IO Unit := do
  let [challengePath, solutionPath] := args
    | throw (IO.userError "Usage: lean --run Compare.lean CHALLENGE.olean SOLUTION.olean")
  let challenge ← loadDecls challengePath
  let solution ← loadDecls solutionPath
  for (name, claim) in challenge.toList do
    let some proof := solution[solutionName name]?
      | throw (IO.userError s!"Solution is missing {name}")
    compareDecl claim proof
  IO.println s!"Compared {challenge.size} elaborated Challenge declarations with Solution."
