module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Identity Mapping on Real Vector Space from Chebyshev to Euclidean Metric is Continuous\"", "url": "https://proofwiki.org/wiki/Identity_Mapping_on_Real_Vector_Space_from_Chebyshev_to_Euclidean_Metric_is_Continuous"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mrbw2tuu.lean"], "exit": 0}, "proof_sha256": "8c87e30d317104599bc447355160a7bbdc7f95ce14a4133e5f53b37d5d5b27e6", "stored_at": "2026-11-24T17:00:42+00:00"}
-/

public section

/--
Let $\R^n$ be an [[Definition:Dimension of Vector Space|$n$-dimensional]] [[Definition:Real Vector Space|real vector space]].
Let $d_2$ be the [[Definition:Euclidean Metric/Real Vector Space|Euclidean metric]] on $\R^n$.
Let $d_\infty$ be the [[Definition:Chebyshev Distance/Real Vector Space|Chebyshev distance]] on $\R^n$.
Let $I: \R^n \to \R^n$ be the [[Definition:Identity Mapping|identity mapping]] from $\R^n$ to itself.
Then the [[Definition:Mapping|mapping]]:
:$I: \struct {\R^n, d_\infty} \to \struct {\R^n, d_2}$
is [[Definition:Continuous Mapping (Metric Spaces)|$\tuple {d_\infty, d_2}$-continuous]].

Citation: {"source": "ProofWiki, \"Identity Mapping on Real Vector Space from Chebyshev to Euclidean Metric is Continuous\"", "url": "https://proofwiki.org/wiki/Identity_Mapping_on_Real_Vector_Space_from_Chebyshev_to_Euclidean_Metric_is_Continuous", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10578_fb7c1211a6 : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Fin n → ℝ, (∀ i : Fin n, |x i - y i| < δ) → Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) < ε := by
  intro n ε hε
  let δ : ℝ := ε / ((n : ℝ) + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy
  have hfactor : 0 < ((n : ℝ) + 1) ^ 2 - (n : ℝ) := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hbound : (n : ℝ) * δ ^ 2 < ε ^ 2 := by
    dsimp [δ]
    have heps : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hden : 0 < (n : ℝ) + 1 := by positivity
    field_simp
    nlinarith [mul_pos heps hfactor]
  have hsum : (∑ i : Fin n, (x i - y i) ^ 2) < ε ^ 2 := by
    calc
      (∑ i : Fin n, (x i - y i) ^ 2) ≤ ∑ _i : Fin n, δ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : |x i - y i| ≤ δ := le_of_lt (hxy i)
        have hsq : |x i - y i| ^ 2 ≤ δ ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) (le_of_lt hδ)).2 hi'
        simpa only [sq_abs] using hsq
      _ = (n : ℝ) * δ ^ 2 := by simp
      _ < ε ^ 2 := hbound
  rw [Real.sqrt_lt' hε]
  exact hsum
