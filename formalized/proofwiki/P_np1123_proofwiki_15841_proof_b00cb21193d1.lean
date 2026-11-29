module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Binomial Theorem/Abel's Generalisation/Negative n\"", "url": "https://proofwiki.org/wiki/Binomial_Theorem/Abel's_Generalisation/Negative_n"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-brwrkc4m.lean"], "exit": 0}, "proof_sha256": "b00cb21193d1baedddf488231a6c1c1721411ebb54edc0476b9479c144fd3a96", "stored_at": "2026-11-24T13:00:32+00:00"}
-/

public section

/--
[[Abel's Generalisation of Binomial Theorem]]:
{{:Abel's Generalisation of Binomial Theorem}}
does not hold for $n \in \Z_{< 0}$.

Citation: {"source": "ProofWiki, \"Binomial Theorem/Abel's Generalisation/Negative n\"", "url": "https://proofwiki.org/wiki/Binomial_Theorem/Abel's_Generalisation/Negative_n", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15841_abf814cf8e : ∀ (n : ℤ), n < 0 → ¬ ∀ (x y z : ℝ), (x + y) ^ n = ∑ k ∈ Finset.Icc (0 : ℤ) n, (Nat.choose n.toNat k.toNat : ℝ) * x * (x + (k : ℝ) * z) ^ ((k : ℤ) - 1) * (y - (k : ℝ) * z) ^ (n - k) := by
  intro n hn h
  have hh := h 1 0 0
  simp [Finset.Icc_eq_empty_of_lt hn] at hh
