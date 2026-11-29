module

import Unified.Model
meta import Unified.Model

open Unified

private def rowFrom (ns : Array Nat) (r : Nat) : Row :=
  let j := 6 + 3 * r
  let a := ns[j + 1]!
  let c := ns[j + 2]!
  if ns[j]! = 0 then .halt
  else if ha : 0 < a then .live a c ha
  else .constant c

private def peak (F : Table) (byTime : Bool) (A B : Nat) :
    Nat → List Entry → Nat
  | 0, xs => xs.length
  | t + 1, xs => max xs.length (peak F byTime A B t (layer F byTime A B (t + 1) xs).2)

private def runCase (ns : Array Nat) : IO String := do
  let M := ns[0]!
  if hM : 0 < M then
    if ns.size = 6 + 3 * M then
      let F : Table := ⟨M, hM, fun r => rowFrom ns r.val⟩
      let (L, U, T, A, B) := (ns[1]!, ns[2]!, ns[3]!, ns[4]!, ns[5]!)
      let xs := initialEntries F L U
      return s!"{exactCount F L U T A B} {byTimeCount F L U T A B} {peak F false A B T xs} {peak F true A B T xs}"
  throw (IO.userError "invalid table")

public def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let tokens := line.trimAscii.toString.splitOn " "
    let some values := tokens.mapM String.toNat? | throw (IO.userError "expected integers")
    stdout.putStrLn (← runCase values.toArray)
