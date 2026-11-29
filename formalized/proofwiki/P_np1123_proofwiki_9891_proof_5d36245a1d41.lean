module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Logarithm of x squared minus a squared\"", "url": "https://proofwiki.org/wiki/Primitive_of_Logarithm_of_x_squared_minus_a_squared"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-gsswbwrw.lean"], "exit": 0}, "proof_sha256": "5d36245a1d41755516a9e063e048582528cd819c7c4dab6565e6c9eb18f70eae", "stored_at": "2026-11-24T13:00:29+00:00"}
-/

public section

/--
:$\displaystyle \int \ln \left({x^2 - a^2}\right) \rd x = x \ln \left({x^2 - a^2}\right) - 2 x + a \ln \left({\frac {x + a} {x - a} }\right) + C$
for $x^2 > a^2$.

Citation: {"source": "ProofWiki, \"Primitive of Logarithm of x squared minus a squared\"", "url": "https://proofwiki.org/wiki/Primitive_of_Logarithm_of_x_squared_minus_a_squared", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9891_9deb6817b0 : ∀ a x : ℝ, x ^ 2 > a ^ 2 → HasDerivAt (fun x : ℝ => x * Real.log (x ^ 2 - a ^ 2) - 2 * x + a * Real.log ((x + a) / (x - a))) (Real.log (x ^ 2 - a ^ 2)) x := by
  intro a x h
  have hpos : 0 < x ^ 2 - a ^ 2 := by linarith
  have hxm : x - a ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at h
    exact (lt_irrefl _) h
  have hxp : x + a ≠ 0 := by
    intro he
    rw [show x = -a by linarith] at h
    norm_num at h
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hg : HasDerivAt (fun y : ℝ => y ^ 2 - a ^ 2) (2 * x) x := by
    convert hsq.sub (hasDerivAt_const x (a ^ 2)) using 1; simp
  have hlg : HasDerivAt (fun y : ℝ => Real.log (y ^ 2 - a ^ 2))
      ((2 * x) / (x ^ 2 - a ^ 2)) x := by
    simpa using hg.log (ne_of_gt hpos)
  have hfirst : HasDerivAt (fun y : ℝ => y * Real.log (y ^ 2 - a ^ 2))
      (Real.log (x ^ 2 - a ^ 2) + x * ((2 * x) / (x ^ 2 - a ^ 2))) x := by
    convert (hasDerivAt_id' x).mul hlg using 1; ring
  have hlin : HasDerivAt (fun y : ℝ => -2 * y) (-2) x := by
    simpa using (hasDerivAt_id' x).const_mul (-2)
  have hnum : HasDerivAt (fun y : ℝ => y + a) 1 x := by
    simpa using (hasDerivAt_id' x).add_const a
  have hden : HasDerivAt (fun y : ℝ => y - a) 1 x := by
    simpa using (hasDerivAt_id' x).sub_const a
  have hrat : HasDerivAt (fun y : ℝ => (y + a) / (y - a))
      ((1 * (x - a) - (x + a) * 1) / (x - a) ^ 2) x := by
    convert hnum.div hden hxm using 1
  have hrat0 : (x + a) / (x - a) ≠ 0 := div_ne_zero hxp hxm
  have hlograt : HasDerivAt (fun y : ℝ => Real.log ((y + a) / (y - a)))
      (((1 * (x - a) - (x + a) * 1) / (x - a) ^ 2) / ((x + a) / (x - a))) x := by
    simpa using hrat.log hrat0
  have hthird : HasDerivAt (fun y : ℝ => a * Real.log ((y + a) / (y - a)))
      (a * (((1 * (x - a) - (x + a) * 1) / (x - a) ^ 2) / ((x + a) / (x - a)))) x := by
    simpa using hlograt.const_mul a
  convert (hfirst.add hlin).add hthird using 1
  · ext y
    simp [div_eq_mul_inv]; ring
  · field_simp [hpos.ne', hxm, hxp]; ring
