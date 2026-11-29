module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Reciprocal of p squared by square of Sine of a x minus q squared by square of Cosine of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_p_squared_by_square_of_Sine_of_a_x_minus_q_squared_by_square_of_Cosine_of_a_x"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-c8gr8rjv.lean"], "exit": 0}, "proof_sha256": "b5187e60523b917704b242e894d46627a4e31b46d8813e685f95139e1deb8ac1", "stored_at": "2026-11-24T14:00:34+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {\d x} {p^2 \sin^2 a x - q^2 \cos^2 a x} = \frac 1 {2 a p q} \ln \size {\frac {p \tan a x - q} {p \tan a x + q} } + C$

Citation: {"source": "ProofWiki, \"Primitive of Reciprocal of p squared by square of Sine of a x minus q squared by square of Cosine of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_p_squared_by_square_of_Sine_of_a_x_minus_q_squared_by_square_of_Cosine_of_a_x", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9762_0158d27378 : ∀ (p q a x C : ℝ),
  a * p * q ≠ 0 →
  Real.cos (a * x) ≠ 0 →
  p * Real.tan (a * x) - q ≠ 0 →
  p * Real.tan (a * x) + q ≠ 0 →
  HasDerivAt
    (fun y : ℝ =>
      1 / (2 * a * p * q) *
        Real.log (abs ((p * Real.tan (a * y) - q) /
          (p * Real.tan (a * y) + q))) + C)
    (1 / (p ^ 2 * (Real.sin (a * x)) ^ 2 -
      q ^ 2 * (Real.cos (a * x)) ^ 2)) x := by
  intro p q a x C ha hcos hu hv
  let u : ℝ → ℝ := fun y => p * Real.tan (a * y) - q
  let v : ℝ → ℝ := fun y => p * Real.tan (a * y) + q
  let d : ℝ := p * (1 / Real.cos (a * x) ^ 2 * a)
  have ha0 : a ≠ 0 := by
    intro h
    subst a
    simp at ha
  have hp0 : p ≠ 0 := by
    intro h
    subst p
    simp at ha
  have hq0 : q ≠ 0 := by
    intro h
    subst q
    simp at ha
  have ha2 : 2 * a * p * q ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha0) hp0) hq0
  have htan : HasDerivAt (fun y : ℝ => Real.tan (a * y))
      (1 / Real.cos (a * x) ^ 2 * a) x :=
    (Real.hasDerivAt_tan hcos).comp x (hasDerivAt_const_mul a)
  have hu' : HasDerivAt u d x := by
    simpa [u, d] using (htan.const_mul p).sub_const q
  have hv' : HasDerivAt v d x := by
    simpa [v, d] using (htan.const_mul p).add_const q
  have hux : u x ≠ 0 := by simpa [u] using hu
  have hvx : v x ≠ 0 := by simpa [v] using hv
  have hquot : u x / v x ≠ 0 := div_ne_zero hux hvx
  have hquot' : HasDerivAt (fun y => u y / v y)
      ((d * v x - u x * d) / v x ^ 2) x := hu'.div hv' hvx
  have hlog : HasDerivAt (fun y => Real.log (abs (u y / v y)))
      (((d * v x - u x * d) / v x ^ 2) / (u x / v x)) x := by
    have hb := hquot'.log hquot
    exact hb.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => Real.log_abs _)
  have hden : p ^ 2 * (Real.sin (a * x)) ^ 2 -
      q ^ 2 * (Real.cos (a * x)) ^ 2 =
      (Real.cos (a * x)) ^ 2 * u x * v x := by
    dsimp [u, v]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    ring
  have hfinal :
      1 / (2 * a * p * q) *
        (((d * v x - u x * d) / v x ^ 2) / (u x / v x)) =
        1 / (p ^ 2 * (Real.sin (a * x)) ^ 2 -
          q ^ 2 * (Real.cos (a * x)) ^ 2) := by
    rw [hden]
    field_simp [hcos, hux, hvx, ha2]
    dsimp [d, u, v]
    field_simp [hcos]
    ring
  change HasDerivAt
    (fun y : ℝ => 1 / (2 * a * p * q) * Real.log (abs (u y / v y)) + C)
    (1 / (p ^ 2 * (Real.sin (a * x)) ^ 2 -
      q ^ 2 * (Real.cos (a * x)) ^ 2)) x
  have hmain := (hlog.const_mul (1 / (2 * a * p * q))).add_const C
  exact hmain.congr_deriv hfinal
