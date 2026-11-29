module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Image of Integer Square Function\"", "url": "https://proofwiki.org/wiki/Image_of_Integer_Square_Function"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-bscmw1lp.lean"], "exit": 0}, "proof_sha256": "1b5971eb784805522b71324d95bd2a755a2a2be931bd7482321e62293ed674cd", "stored_at": "2026-11-24T12:00:33+00:00"}
-/

public section

/--
The [[Definition:Image of Mapping|image]] of the [[Definition:Integer Square Function|integer square function]] is the [[Definition:Set|set]] of [[Definition:Square Number|square numbers]].

Citation: {"source": "ProofWiki, \"Image of Integer Square Function\"", "url": "https://proofwiki.org/wiki/Image_of_Integer_Square_Function", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16587_c67ecbc48b : Set.range (fun n : ℤ => n ^ 2) = {m : ℤ | IsSquare m} := by
  ext m
  simp only [Set.mem_range, IsSquare, pow_two]
  constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨x, hx.symm⟩
