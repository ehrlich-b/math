module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Reciprocal of x squared plus a squared squared\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_x_squared_plus_a_squared_squared"}
Model: gpt-6-luna
Run ID: chunk-1124-084435-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8tlva63o.lean"], "exit": 0}, "proof_sha256": "a1ac3a79a982b54ed571e80bba40ca7decc590a7225de1e6e83179ee4371c10a", "stored_at": "2026-11-24T15:00:51+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {\d x} {\paren {x^2 + a^2}^2} = \frac x {2 a^2 \paren {x^2 + a^2} } + \frac 1 {2 a^3} \arctan \frac x a + C$

Citation: {"source": "ProofWiki, \"Primitive of Reciprocal of x squared plus a squared squared\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_x_squared_plus_a_squared_squared", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9372_de92ec030e : ∀ (a x C : ℝ), a ≠ 0 → HasDerivAt (fun x => x / (2 * a ^ 2 * (x ^ 2 + a ^ 2)) + (1 / (2 * a ^ 3)) * Real.arctan (x / a) + C) (1 / (x ^ 2 + a ^ 2) ^ 2) x := by
  intro a x C ha
  have hsum : x ^ 2 + a ^ 2 ≠ 0 := by
    nlinarith [sq_nonneg x, sq_pos_of_ne_zero ha]
  have hden : 2 * a ^ 2 * (x ^ 2 + a ^ 2) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) hsum
  have hpoly : HasDerivAt (fun y : ℝ => y ^ 2 + a ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (a ^ 2)
  have hdenfun : HasDerivAt (fun y : ℝ => 2 * a ^ 2 * (y ^ 2 + a ^ 2))
      (2 * a ^ 2 * (2 * x)) x := by
    exact hpoly.const_mul (2 * a ^ 2)
  have hfirst : HasDerivAt (fun y : ℝ => y / (2 * a ^ 2 * (y ^ 2 + a ^ 2)))
      (((2 * a ^ 2 * (x ^ 2 + a ^ 2)) * 1 - x * (2 * a ^ 2 * (2 * x))) /
        (2 * a ^ 2 * (x ^ 2 + a ^ 2)) ^ 2) x := by
    convert (hasDerivAt_id x).div hdenfun hden using 1
    · ext y
      simp only [Pi.div_apply, id_eq]
    · simp only [id_eq]
      ring
  have harg : HasDerivAt (fun y : ℝ => y / a) (1 / a) x := by
    simpa using (hasDerivAt_id x).div_const a
  have hatan : HasDerivAt (fun y : ℝ => Real.arctan (y / a))
      (1 / (1 + (x / a) ^ 2) * (1 / a)) x := harg.arctan
  have hscaled := hatan.const_mul (1 / (2 * a ^ 3))
  have htotal := hfirst.add hscaled |>.add_const C
  convert htotal using 1; field_simp [ha, hsum, hden]; ring
