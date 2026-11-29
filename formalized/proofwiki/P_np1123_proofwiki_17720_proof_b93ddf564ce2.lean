module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Square Sum of Three Consecutive Triangular Numbers\"", "url": "https://proofwiki.org/wiki/Square_Sum_of_Three_Consecutive_Triangular_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6gb72e_u.lean"], "exit": 0}, "proof_sha256": "b93ddf564ce2e297fbc229ebf05043a3e325a47b44cad97306ad3633cc2c739a", "stored_at": "2026-11-24T15:01:19+00:00"}
-/

public section

/--
Let $T_n$ denote the $n$th [[Definition:Triangular Number|triangular number]] for $n \in \Z_{>0}$ a [[Definition:Strictly Positive Integer|(strictly) positive integer]].
Let $T_n + T_{n + 1} + T_{n + 2}$ be a [[Definition:Square Number|square number]].
Then at least one value of $n$ fulfils this condition:
:$n = 5$

Citation: {"source": "ProofWiki, \"Square Sum of Three Consecutive Triangular Numbers\"", "url": "https://proofwiki.org/wiki/Square_Sum_of_Three_Consecutive_Triangular_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17720_2a386cac39 : ∃ n : ℕ, 0 < n ∧ n = 5 ∧ ∃ k : ℕ, n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 + (n + 2) * (n + 3) / 2 = k * k := by
  exact ⟨5, by norm_num, rfl, 8, by norm_num⟩
