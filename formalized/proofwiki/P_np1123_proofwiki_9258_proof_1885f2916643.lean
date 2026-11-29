module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Reciprocal of x squared by a x + b\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_x_squared_by_a_x_+_b"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ihz750bh.lean"], "exit": 0}, "proof_sha256": "1885f29166436ff7925c8a2bbbf6b6bd75fb6ae8814f87ad29362e7de02ba659", "stored_at": "2026-11-24T14:00:32+00:00"}
-/

public section

/--
:$\ds \int \frac {\d x} {x^2 \paren {a x + b} } = -\frac 1 {b x} + \frac a {b^2} \ln \size {\frac {a x + b} x} + C$

Citation: {"source": "ProofWiki, \"Primitive of Reciprocal of x squared by a x + b\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_x_squared_by_a_x_+_b", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9258_589c2f1f50 : ∀ (a b C x : ℝ), b ≠ 0 → x ≠ 0 → a * x + b ≠ 0 → HasDerivAt (fun y : ℝ => -(1 / (b * y)) + (a / b ^ 2) * Real.log |(a * y + b) / y| + C) (1 / (x ^ 2 * (a * x + b))) x := by
  intro a b C x hb hx hab
  let q : ℝ → ℝ := fun y => (a * y + b) / y
  have hq : HasDerivAt q ((a * x - (a * x + b) * 1) / x ^ 2) x := by
    dsimp [q]
    exact ((hasDerivAt_const_mul (x := x) a).add_const b).div (hasDerivAt_id x) hx
  have hq0 : q x ≠ 0 := by
    exact div_ne_zero hab hx
  have hlog : HasDerivAt (fun y => Real.log |q y|)
      ((q x)⁻¹ * ((a * x - (a * x + b) * 1) / x ^ 2)) x := by
    convert (Real.hasDerivAt_log hq0).comp x hq using 1
    · funext y
      exact Real.log_abs (q y)
  have hfirst : HasDerivAt (fun y : ℝ => -(1 / (b * y)))
      (-((0 * (b * x) - 1 * b) / (b * x) ^ 2)) x := by
    convert (((hasDerivAt_const (x := x) (c := (1 : ℝ))).div
      (hasDerivAt_const_mul (x := x) b) (mul_ne_zero hb hx)).neg) using 1
  have hsum := (hfirst.add (hlog.const_mul (a / b ^ 2))).add
    (hasDerivAt_const (x := x) (c := C))
  dsimp [q] at hsum ⊢
  have hab'' : x * a + b ≠ 0 := by
    simpa [mul_comm] using hab
  apply hsum.congr_deriv
  field_simp [hb, hx, hab, hab'']
  ring
