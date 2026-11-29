module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Odd Integers under Addition do not form Subgroup of Integers\"", "url": "https://proofwiki.org/wiki/Odd_Integers_under_Addition_do_not_form_Subgroup_of_Integers"}
Model: gpt-6-luna
Run ID: chunk-1124-082513-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-52lz28xf.lean"], "exit": 0}, "proof_sha256": "42481d752ee6f0e8059f254a10dc55e79fb402c3a37a3af17a56a7b96b26af84", "stored_at": "2026-11-24T14:00:36+00:00"}
-/

public section

/--
Let $S$ denote the [[Definition:Odd Integer|set of odd integers]].
Then $\struct {S, +}$ is not a [[Definition:Subgroup|subgroup]] of the [[Definition:Additive Group of Integers|additive group of integers]] $\struct {\Z, +}$.

Citation: {"source": "ProofWiki, \"Odd Integers under Addition do not form Subgroup of Integers\"", "url": "https://proofwiki.org/wiki/Odd_Integers_under_Addition_do_not_form_Subgroup_of_Integers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18883_d1910c1809 : ¬ ∃ H : AddSubgroup ℤ, (H : Set ℤ) = {z : ℤ | ∃ k : ℤ, z = 2 * k + 1} := by
  rintro ⟨H, hH⟩
  have hz : (0 : ℤ) ∈ (H : Set ℤ) := H.zero_mem
  rw [hH] at hz
  rcases hz with ⟨k, hk⟩
  omega
