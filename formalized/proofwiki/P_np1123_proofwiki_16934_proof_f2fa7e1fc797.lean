module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence of q for which j - qk is Positive\"", "url": "https://proofwiki.org/wiki/Existence_of_q_for_which_j_-_qk_is_Positive"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-azcgmo_v.lean"], "exit": 0}, "proof_sha256": "f2fa7e1fc79775aa701ce4ad09f3cf6e533011e31ac92874b42070534477560b", "stored_at": "2026-11-24T14:00:37+00:00"}
-/

public section

/--
Let $j, k \in \Z$ be [[Definition:Integer|integers]] such that $k > 0$.
Then there exist $q \in \Z$ such that $j - q k > 0$.

Citation: {"source": "ProofWiki, \"Existence of q for which j - qk is Positive\"", "url": "https://proofwiki.org/wiki/Existence_of_q_for_which_j_-_qk_is_Positive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16934_b8d1d96717 : ∀ j k : ℤ, k > 0 → ∃ q : ℤ, j - q * k > 0 := by
  intro j k hk
  refine ⟨-(j ^ 2 + 1), ?_⟩
  have hk' : 1 ≤ k := by omega
  have hnonneg : 0 ≤ j ^ 2 + 1 := by positivity
  have hmul : j ^ 2 + 1 ≤ (j ^ 2 + 1) * k := by
    simpa using mul_le_mul_of_nonneg_left hk' hnonneg
  nlinarith [sq_nonneg (2 * j + 1), hmul]
