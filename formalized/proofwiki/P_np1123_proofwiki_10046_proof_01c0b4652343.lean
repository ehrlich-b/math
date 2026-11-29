module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of x by Inverse Hyperbolic Cotangent of x over a\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_by_Inverse_Hyperbolic_Cotangent_of_x_over_a"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-hl0eo0ka.lean"], "exit": 0}, "proof_sha256": "01c0b4652343424e3ce49dbe3c83446e78f8a07edc08f55862dd00b8c97d3d15", "stored_at": "2026-11-24T15:00:53+00:00"}
-/

public section

/--
:$\displaystyle \int x \coth^{-1} \frac x a \rd x = \frac {a x} 2 + \frac {x^2 - a^2} 2 \coth^{-1} \frac x a + C$

Citation: {"source": "ProofWiki, \"Primitive of x by Inverse Hyperbolic Cotangent of x over a\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_by_Inverse_Hyperbolic_Cotangent_of_x_over_a", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10046_89472130e7 : ∀ (a x : ℝ), a ≠ 0 → |a| < |x| → HasDerivAt (fun y : ℝ => a * y / 2 + (y ^ 2 - a ^ 2) / 2 * (Real.log ((y + a) / (y - a)) / 2)) (x * (Real.log ((x + a) / (x - a)) / 2)) x := by
  intro a x ha hax
  have hsq : a ^ 2 < x ^ 2 := by
    have hdiff : 0 < |x| - |a| := by linarith
    have hsum : 0 < |x| + |a| := by have := abs_nonneg a; linarith
    have habs : |a| ^ 2 < |x| ^ 2 := by
      have hmul := mul_pos hdiff hsum
      nlinarith
    simpa only [sq_abs] using habs
  have hden : x - a ≠ 0 := by
    intro h
    have hx : x = a := sub_eq_zero.mp h
    rw [hx] at hsq
    exact (lt_irrefl _) hsq
  have hnum : x + a ≠ 0 := by
    intro h
    have hx : x = -a := by linarith
    rw [hx] at hsq
    have hs : (-a) ^ 2 = a ^ 2 := by ring
    rw [hs] at hsq
    exact (lt_irrefl _) hsq
  have hsq' : x ^ 2 - a ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  have hprod : 0 < (x + a) * (x - a) := by
    nlinarith
  have hdenpos : 0 < (x - a) ^ 2 := sq_pos_of_ne_zero hden
  have hqpos : 0 < (x + a) / (x - a) := by
    calc
      (x + a) / (x - a) = ((x + a) * (x - a)) / (x - a) ^ 2 := by
        field_simp [hden]
      _ > 0 := div_pos hprod hdenpos
  have hqne : (x + a) / (x - a) ≠ 0 := ne_of_gt hqpos
  have hplus : HasDerivAt (fun y : ℝ => y + a) 1 x := by
    simpa using (hasDerivAt_id x).add_const a
  have hminus : HasDerivAt (fun y : ℝ => y - a) 1 x := by
    simpa using (hasDerivAt_id x).sub_const a
  have hq0 : HasDerivAt (fun y : ℝ => (y + a) / (y - a))
      (((x - a) - (x + a)) / (x - a) ^ 2) x := by
    convert hplus.div hminus hden using 1; ring
  have hq : HasDerivAt (fun y : ℝ => (y + a) / (y - a))
      (-2 * a / (x - a) ^ 2) x := by
    convert hq0 using 1; ring
  have hlog : HasDerivAt (fun y : ℝ => Real.log ((y + a) / (y - a)))
      (((x + a) / (x - a))⁻¹ * (-2 * a / (x - a) ^ 2)) x := by
    convert (Real.hasDerivAt_log hqne).comp x hq using 1
    funext y
    congr 1
  have hlogHalf : HasDerivAt (fun y : ℝ => Real.log ((y + a) / (y - a)) / 2)
      (-a / (x ^ 2 - a ^ 2)) x := by
    convert hlog.div_const 2 using 1; field_simp [hden, hnum, hsq']; ring
  have hfirst : HasDerivAt (fun y : ℝ => a * y / 2) (a / 2) x := by
    convert ((hasDerivAt_id x).const_mul a).div_const 2 using 1
    funext y
    dsimp
    ring
  have hy2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).pow 2 using 1
    · funext y
      rfl
    · simp [id]
  have hpoly : HasDerivAt (fun y : ℝ => (y ^ 2 - a ^ 2) / 2) x x := by
    convert (hy2.sub_const (a ^ 2)).div_const 2 using 1; ring
  have hprodFun : HasDerivAt
      (fun y : ℝ => (y ^ 2 - a ^ 2) / 2 * (Real.log ((y + a) / (y - a)) / 2))
      (x * (Real.log ((x + a) / (x - a)) / 2) +
        (x ^ 2 - a ^ 2) / 2 * (-a / (x ^ 2 - a ^ 2))) x := by
    convert hpoly.mul hlogHalf using 1
  have hall := hfirst.add hprodFun
  convert hall using 1; field_simp [hsq']; ring
