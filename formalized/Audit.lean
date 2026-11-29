module

import Lean
import all Lean.Util.CollectAxioms

open Lean

/-- Inspect kernel declaration bodies, including private helpers and imported dependencies. -/
def audit (env : Environment) (modules : Array Name) : IO UInt32 := do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut bad := 0
  let mut names : NameSet := {}
  let mut candidates : Array (Name × Name) := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod
      | throw <| IO.userError s!"missing module {mod}"
    let data := env.header.moduleData[idx.toNat]!
    if data.constNames.isEmpty then
      throw <| IO.userError s!"no declarations in {mod}"
    for name in data.constNames do
      if names.contains name then
        throw <| IO.userError s!"duplicate declaration {name} in {mod}"
      if env.getModuleIdxFor? name != some idx || (env.checked.get.find? name).isNone then
        throw <| IO.userError s!"cannot audit {mod}.{name}"
      names := names.insert name
      candidates := candidates.push (mod, name)
  -- All modules share the same Mathlib environment. Reuse Lean's cache
  -- across declarations and inspect bodies in the complete private view.
  let results := CollectAxioms.runM env do
    candidates.mapM fun (mod, name) => do
      let axioms ← CollectAxioms.collectAndGet (fun _ _ => none) name
      return (mod, name, axioms.filter (fun a => !allowed.contains a))
  for (mod, name, axioms) in results do
    count := count + 1
    unless axioms.isEmpty do
      IO.eprintln s!"{mod}: {name} uses forbidden axioms {axioms}"
      bad := bad + 1
  IO.println s!"Audited {count} declarations in {modules.size} modules; {bad} violations"
  return if bad == 0 then 0 else 1

public unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    throw <| IO.userError "pass at least one exported .lean path"
  initSearchPath (← findSysroot)
  let modules := args.toArray.map fun path =>
    (System.FilePath.mk path).withExtension "" |>.components.foldl Name.mkStr .anonymous
  withImportModules (modules.map fun m => { module := m }) {} (audit · modules)
