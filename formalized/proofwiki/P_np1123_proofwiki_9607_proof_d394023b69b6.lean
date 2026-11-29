module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Reciprocal of x by x cubed plus a cubed squared\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_x_by_x_cubed_plus_a_cubed_squared"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8nt6wzpy.lean"], "exit": 0}, "proof_sha256": "d394023b69b6522baf97be85e6b23b8e03870474b249978c4f27ab9cff676083", "stored_at": "2026-11-24T13:00:35+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {\mathrm d x} {x \left({x^3 + a^3}\right)^2} = \frac 1 {3 a^3 \left({x^3 + a^3}\right)} + \frac 1 {3 a^6} \ln \left\vert{\frac {x^3} {x^3 + a^3} }\right\vert$

Citation: {"source": "ProofWiki, \"Primitive of Reciprocal of x by x cubed plus a cubed squared\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_x_by_x_cubed_plus_a_cubed_squared", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9607_f1a9fa2576 : ∀ (a x : ℝ), a ≠ 0 → x ≠ 0 → x ^ 3 + a ^ 3 ≠ 0 →
  deriv (fun t : ℝ =>
    1 / (3 * a ^ 3 * (t ^ 3 + a ^ 3)) +
      1 / (3 * a ^ 6) * Real.log |t ^ 3 / (t ^ 3 + a ^ 3)|) x =
    1 / (x * (x ^ 3 + a ^ 3) ^ 2) := by
  intro a x ha hx hden
  have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    have hf : (fun t : ℝ => t ^ 3) = id ^ 3 := by
      funext t
      rfl
    rw [hf]
    simpa using (hasDerivAt_id x).pow 3
  have hd : HasDerivAt (fun t : ℝ => t ^ 3 + a ^ 3) (3 * x ^ 2) x := by
    simpa using hp.add_const (a ^ 3)
  have hq := hd.const_mul (3 * a ^ 3)
  have hq0 : 3 * a ^ 3 * (x ^ 3 + a ^ 3) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)) hden
  have hfirst : HasDerivAt (fun t : ℝ => 1 / (3 * a ^ 3 * (t ^ 3 + a ^ 3)))
      (-((3 * a ^ 3) * (3 * x ^ 2)) / (3 * a ^ 3 * (x ^ 3 + a ^ 3)) ^ 2) x := by
    have h := hq.inv hq0
    have heq : (fun y : ℝ => 3 * a ^ 3 * (y ^ 3 + a ^ 3))⁻¹ =
        (fun t : ℝ => 1 / (3 * a ^ 3 * (t ^ 3 + a ^ 3))) := by
      funext t
      simp
    rw [heq] at h
    exact h
  have hratio0 : x ^ 3 / (x ^ 3 + a ^ 3) ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 hx) hden
  have hr := hp.div hd hden
  have hlog : HasDerivAt
      (fun t : ℝ => Real.log |t ^ 3 / (t ^ 3 + a ^ 3)|)
      (((3 * x ^ 2 * (x ^ 3 + a ^ 3) - x ^ 3 * (3 * x ^ 2)) /
        (x ^ 3 + a ^ 3) ^ 2) / (x ^ 3 / (x ^ 3 + a ^ 3))) x := by
    convert hr.log hratio0 using 1
    ext t
    simp [Real.log_abs]
  have hsecond := hlog.const_mul (1 / (3 * a ^ 6))
  have htotal := hfirst.add hsecond
  have hfun :
      (fun t : ℝ => 1 / (3 * a ^ 3 * (t ^ 3 + a ^ 3)) +
        1 / (3 * a ^ 6) * Real.log |t ^ 3 / (t ^ 3 + a ^ 3)|) =
      (fun t : ℝ => 1 / (3 * a ^ 3 * (t ^ 3 + a ^ 3))) +
        (fun t : ℝ => 1 / (3 * a ^ 6) * Real.log |t ^ 3 / (t ^ 3 + a ^ 3)|) := by
    funext t
    rfl
  rw [hfun, htotal.deriv]
  field_simp [ha, hx, hden, hratio0]
  ring
