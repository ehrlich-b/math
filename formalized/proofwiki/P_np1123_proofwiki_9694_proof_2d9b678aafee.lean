module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Reciprocal of Power of Sine of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_Power_of_Sine_of_a_x"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mk4oqrbk.lean"], "exit": 0}, "proof_sha256": "2d9b678aafeebcdd057c5d7a8dbfd51bcd4c55777581ee79b668e9c2745128be", "stored_at": "2026-11-24T12:00:45+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {\mathrm d x} {\sin^n a x} = \frac {- \cos a x} {a \left({n - 1}\right) \sin^{n - 1} a x} + \frac {n - 2} {n - 1} \int \frac {\mathrm d x} {\sin^{n - 2} a x}$

Citation: {"source": "ProofWiki, \"Primitive of Reciprocal of Power of Sine of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_Power_of_Sine_of_a_x", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9694_1f5df09e45 : ∀ (a : ℝ) (n : ℕ) (F : ℝ → ℝ) (x : ℝ),
    2 ≤ n → a ≠ 0 → Real.sin (a * x) ≠ 0 →
    HasDerivAt F ((Real.sin (a * x)) ^ (n - 2))⁻¹ x →
    HasDerivAt
      (fun y : ℝ =>
        -Real.cos (a * y) /
            (a * ((n : ℝ) - 1) * (Real.sin (a * y)) ^ (n - 1)) +
          (((n : ℝ) - 2) / ((n : ℝ) - 1)) * F y)
      ((Real.sin (a * x)) ^ n)⁻¹ x := by
  intro a n F x hn ha hs hF
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (n : ℝ) - 1 ≠ 0 := by linarith
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (a * y))
      (a * Real.cos (a * x)) x := by
    convert (Real.hasDerivAt_sin (a * x)).comp x
      ((hasDerivAt_id x).const_mul a) using 1
    · ext y
      rfl
    · ring
  have hcos : HasDerivAt (fun y : ℝ => Real.cos (a * y))
      (-a * Real.sin (a * x)) x := by
    convert (Real.hasDerivAt_cos (a * x)).comp x
      ((hasDerivAt_id x).const_mul a) using 1
    · ext y
      rfl
    · ring
  have hpow : HasDerivAt (fun y : ℝ => (Real.sin (a * y)) ^ (n - 1))
      (((n : ℝ) - 1) * (Real.sin (a * x)) ^ (n - 2) *
        (a * Real.cos (a * x))) x := by
    have he : n - 1 - 1 = n - 2 := by omega
    convert hsin.pow (n - 1) using 1
    rw [he]
    rw [Nat.cast_sub (by omega)]
    ring
  have hden : HasDerivAt
      (fun y : ℝ => a * ((n : ℝ) - 1) * (Real.sin (a * y)) ^ (n - 1))
      (a * ((n : ℝ) - 1) * (((n : ℝ) - 1) *
        (Real.sin (a * x)) ^ (n - 2) * (a * Real.cos (a * x)))) x := by
    exact hpow.const_mul (a * ((n : ℝ) - 1))
  have hden_ne : a * ((n : ℝ) - 1) * (Real.sin (a * x)) ^ (n - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hk) (pow_ne_zero _ hs)
  have hnum : HasDerivAt (fun y : ℝ => -Real.cos (a * y))
      (a * Real.sin (a * x)) x := by
    convert hcos.neg using 1
    ring
  have hq := hnum.div hden hden_ne
  have hq' := hF.const_mul (((n : ℝ) - 2) / ((n : ℝ) - 1))
  convert hq.add hq' using 1
  simp only [div_eq_mul_inv]
  field_simp [ha, hk, hs]
  have hpow1 : (Real.sin (a * x)) ^ (n - 1) =
      (Real.sin (a * x)) ^ (n - 2) * Real.sin (a * x) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_add, pow_one]
  have hpow2 : (Real.sin (a * x)) ^ n =
      (Real.sin (a * x)) ^ (n - 2) * (Real.sin (a * x)) ^ 2 := by
    calc
      _ = (Real.sin (a * x)) ^ ((n - 2) + 2) := by congr 1; omega
      _ = _ := by rw [pow_add]
  rw [hpow1, hpow2]
  have htrig : Real.cos (a * x) ^ 2 = 1 - Real.sin (a * x) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (a * x)]
  rw [htrig]
  ring
