import Lake
open Lake DSL

-- Keep the package name and dependency declaration aligned with the checker lockfile.
package TauCeti

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "master"

def sourceFamilies : Array Lean.Name :=
  #["proofwiki", "stacks", "arxiv", "thousand-plus"].map Lean.Name.mkSimple

@[default_target]
lean_lib PublicProofs where
  roots := sourceFamilies
  globs := sourceFamilies.map Glob.submodules
