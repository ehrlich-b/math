module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cauchy Sequence in Positive Integers under Scaled Euclidean Metric\"", "url": "https://proofwiki.org/wiki/Cauchy_Sequence_in_Positive_Integers_under_Scaled_Euclidean_Metric"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-b5khgux_.lean"], "exit": 0}, "proof_sha256": "6f40f9401c347c6c051b0cb120f6fbf1cf90d5b2a2a807a1a89c0ca2a6cfde90", "stored_at": "2026-11-24T14:00:30+00:00"}
-/

public section

/--
Let $\Z_{>0}$ be the [[Definition:Set|set]] of [[Definition:Strictly Positive Integer|(strictly) positive integers]].
Let $\delta: \Z_{>0} \times \Z_{>0} \to \R$ be the [[Definition:Scaled Euclidean Metric|scaled Euclidean metric]] on $\Z_{>0}$ defined as:
:$\forall x, y \in \Z_{>0}: \map \delta {x, y} = \dfrac {\size {x - y} } {x y}$
The [[Definition:Sequence|sequence]] $\sequence {x_n}$ in $\Z_{>0}$ defined as:
:$\forall n \in \N: x_n = n$
is a [[Definition:Cauchy Sequence (Metric Space)|Cauchy sequence]] in $\struct {\Z_{>0}, \delta}$.

Citation: {"source": "ProofWiki, \"Cauchy Sequence in Positive Integers under Scaled Euclidean Metric\"", "url": "https://proofwiki.org/wiki/Cauchy_Sequence_in_Positive_Integers_under_Scaled_Euclidean_Metric", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11004_85ef86e4f7 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |(m : ℝ) - (n : ℝ)| / (((m : ℝ) + 1) * ((n : ℝ) + 1)) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have htail : 1 / ((N : ℝ) + 1) < ε := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).2
    have hmul : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hsmall : ∀ a b : ℕ, a ≤ b →
      |(a : ℝ) - (b : ℝ)| / (((a : ℝ) + 1) * ((b : ℝ) + 1)) ≤ 1 / ((a : ℝ) + 1) := by
    intro a b hab
    have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hden : 0 < ((a : ℝ) + 1) * ((b : ℝ) + 1) := by positivity
    have habs : |(a : ℝ) - (b : ℝ)| = (b : ℝ) - (a : ℝ) := by
      rw [abs_of_nonpos (by linarith : (a : ℝ) - (b : ℝ) ≤ 0)]
      ring
    rw [habs]
    calc
      ((b : ℝ) - (a : ℝ)) / (((a : ℝ) + 1) * ((b : ℝ) + 1)) ≤
          ((b : ℝ) + 1) / (((a : ℝ) + 1) * ((b : ℝ) + 1)) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
      _ = 1 / ((a : ℝ) + 1) := by field_simp
  have hinv : ∀ k : ℕ, N ≤ k →
      1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    intro k hk
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1)
    exact_mod_cast (Nat.add_le_add_right hk 1)
  refine ⟨N, ?_⟩
  intro m n hm hn
  rcases le_total m n with hmn | hnm
  · calc
      |(m : ℝ) - (n : ℝ)| / (((m : ℝ) + 1) * ((n : ℝ) + 1)) ≤
          1 / ((m : ℝ) + 1) := hsmall m n hmn
      _ ≤ 1 / ((N : ℝ) + 1) := hinv m hm
      _ < ε := htail
  · have hswap : |(m : ℝ) - (n : ℝ)| = |(n : ℝ) - (m : ℝ)| := by
      rw [show (n : ℝ) - (m : ℝ) = -((m : ℝ) - (n : ℝ)) by ring, abs_neg]
    exact lt_of_le_of_lt
      (by simpa [hswap, mul_comm] using le_trans (hsmall n m hnm) (hinv n hn)) htail
