module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Trigonometric Series is Convergent if Sum of Absolute Values of Coefficients is Convergent\"", "url": "https://proofwiki.org/wiki/Trigonometric_Series_is_Convergent_if_Sum_of_Absolute_Values_of_Coefficients_is_Convergent"}
Model: gpt-6-luna
Run ID: chunk-1124-082513-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-aeoczjwf.lean"], "exit": 0}, "proof_sha256": "dc2336763f9afe7911e76fb337f05326c4dfdd8efc9ec02c1107f66bb2955903", "stored_at": "2026-11-24T14:00:35+00:00"}
-/

public section

/--
Let $\map S x$ be a [[Definition:Trigonometric Series|trigonometric series]]:
:$\map S x = \dfrac {a_0} 2 + \displaystyle \sum_{n \mathop = 1}^\infty \paren {a_n \cos n x + b_n \sin n x}$
Let the [[Definition:Series|series]]:
:$\displaystyle \sum_{n \mathop = 1}^\infty \paren {\size {a_n} + \size {b_n} }$
be [[Definition:Convergent Series of Numbers|convergent]].
Then $S$ is a [[Definition:Convergent Series of Numbers|convergent series]].

Citation: {"source": "ProofWiki, \"Trigonometric Series is Convergent if Sum of Absolute Values of Coefficients is Convergent\"", "url": "https://proofwiki.org/wiki/Trigonometric_Series_is_Convergent_if_Sum_of_Absolute_Values_of_Coefficients_is_Convergent", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15333_463b26a307 : ∀ (a b : ℕ → ℝ), (Summable fun n : ℕ => |a (n + 1)| + |b (n + 1)|) → ∀ x : ℝ, Summable (fun n : ℕ => a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) + b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) := by
  intro a b hab x
  refine Summable.of_norm_bounded (g := fun n : ℕ => |a (n + 1)| + |b (n + 1)|) hab ?_
  intro n
  change |a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
    b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)| ≤ _
  calc
    _ ≤ |a (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)| +
        |b (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)| := abs_add_le _ _
    _ = |a (n + 1)| * |Real.cos (((n + 1 : ℕ) : ℝ) * x)| +
        |b (n + 1)| * |Real.sin (((n + 1 : ℕ) : ℝ) * x)| := by rw [abs_mul, abs_mul]
    _ ≤ |a (n + 1)| * 1 + |b (n + 1)| * 1 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = |a (n + 1)| + |b (n + 1)| := by simp
