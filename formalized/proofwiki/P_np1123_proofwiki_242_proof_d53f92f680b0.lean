module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Inverse of Permutation is Permutation\"", "url": "https://proofwiki.org/wiki/Inverse_of_Permutation_is_Permutation"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-jezskxb1.lean"], "exit": 0}, "proof_sha256": "d53f92f680b04484ddfe06038f6227421dba1dfb0710a2f998095dbf1e63a155", "stored_at": "2026-11-24T15:01:02+00:00"}
-/

public section

/--
If $f$ is a [[Definition:Permutation|permutation]] of $S$, then so is its [[Definition:Inverse of Mapping|inverse]] $f^{-1}$.

Citation: {"source": "ProofWiki, \"Inverse of Permutation is Permutation\"", "url": "https://proofwiki.org/wiki/Inverse_of_Permutation_is_Permutation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_242_cfd852fe8c : ∀ {S : Type*} (f : Equiv.Perm S), Function.Bijective (f⁻¹ : Equiv.Perm S) := by
  intro S f; exact Equiv.bijective _
