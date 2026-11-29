module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of x squared by Arctangent of x over a\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_squared_by_Arctangent_of_x_over_a"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-hi5o6ma2.lean"], "exit": 0}, "proof_sha256": "519a0360a1af5b4dbd9956c989b7ae8f815dc86e33b198fedf5564621d5d1c33", "stored_at": "2026-11-24T15:01:13+00:00"}
-/

public section

/--
:$\displaystyle \int x^2 \arctan \frac x a \ \mathrm d x = \frac {x^3} 3 \arctan \frac x a - \frac {a x^2} 6 + \frac {a^3} 6 \ln \left({x^2 + a^2}\right) + C$

Citation: {"source": "ProofWiki, \"Primitive of x squared by Arctangent of x over a\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_squared_by_Arctangent_of_x_over_a", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9836_ace2faba5b : ∀ (a x : ℝ), a ≠ 0 → HasDerivAt (fun x : ℝ => x ^ 3 / 3 * Real.arctan (x / a) - a * x ^ 2 / 6 + a ^ 3 / 6 * Real.log (x ^ 2 + a ^ 2)) (x ^ 2 * Real.arctan (x / a)) x := by
  intro a x ha
  have hpow2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa [Function.id_def] using (hasDerivAt_id x).fun_pow 2
  have hpow3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    simpa [Function.id_def] using (hasDerivAt_id x).fun_pow 3
  have hquot : HasDerivAt (fun y : ℝ => y / a) (1 / a) x := by
    simpa using (hasDerivAt_id x).div_const a
  have harctan : HasDerivAt (fun y : ℝ => Real.arctan (y / a))
      (1 / (1 + (x / a) ^ 2) * (1 / a)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (x / a)).comp x hquot
  have hpos : 0 < x ^ 2 + a ^ 2 := by positivity
  have harg : HasDerivAt (fun y : ℝ => y ^ 2 + a ^ 2) (2 * x) x := by
    simpa using hpow2.add_const (a ^ 2)
  have hlog : HasDerivAt (fun y : ℝ => Real.log (y ^ 2 + a ^ 2))
      ((x ^ 2 + a ^ 2)⁻¹ * (2 * x)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp x harg
  have hfirst : HasDerivAt (fun y : ℝ => y ^ 3 / 3 * Real.arctan (y / a))
      ((3 * x ^ 2 / 3) * Real.arctan (x / a) +
        (x ^ 3 / 3) * (1 / (1 + (x / a) ^ 2) * (1 / a))) x := by
    convert (hpow3.div_const 3).mul harctan using 1
  have hsecond : HasDerivAt (fun y : ℝ => a * y ^ 2 / 6)
      (a * (2 * x) / 6) x := by
    exact (hpow2.const_mul a).div_const 6
  have hthird : HasDerivAt (fun y : ℝ => a ^ 3 / 6 * Real.log (y ^ 2 + a ^ 2))
      (a ^ 3 / 6 * ((x ^ 2 + a ^ 2)⁻¹ * (2 * x))) x := by
    exact (hlog.const_mul (a ^ 3 / 6))
  have hderiv : HasDerivAt
      (fun y : ℝ => y ^ 3 / 3 * Real.arctan (y / a) - a * y ^ 2 / 6 +
        a ^ 3 / 6 * Real.log (y ^ 2 + a ^ 2))
      ((3 * x ^ 2 / 3) * Real.arctan (x / a) +
        (x ^ 3 / 3) * (1 / (1 + (x / a) ^ 2) * (1 / a)) -
        a * (2 * x) / 6 + a ^ 3 / 6 * ((x ^ 2 + a ^ 2)⁻¹ * (2 * x))) x := by
    convert (hfirst.sub hsecond).add hthird using 1
  have hden : 1 + (x / a) ^ 2 ≠ 0 := by positivity
  have hvalue :
      (3 * x ^ 2 / 3) * Real.arctan (x / a) +
        (x ^ 3 / 3) * (1 / (1 + (x / a) ^ 2) * (1 / a)) -
        a * (2 * x) / 6 + a ^ 3 / 6 * ((x ^ 2 + a ^ 2)⁻¹ * (2 * x)) =
        x ^ 2 * Real.arctan (x / a) := by
    field_simp [ha, hden, hpos.ne']
    ring
  simpa only [hvalue] using hderiv
