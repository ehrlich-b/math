module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Derivative of Inverse Hyperbolic Tangent of x over a/Corollary\"", "url": "https://proofwiki.org/wiki/Derivative_of_Inverse_Hyperbolic_Tangent_of_x_over_a/Corollary"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-oula06oc.lean"], "exit": 0}, "proof_sha256": "dff35d45c19095d25d82cd4a908d8dbb70c8cb3904b3db7bb5f9e2b3bff58c98", "stored_at": "2026-11-24T14:00:25+00:00"}
-/

public section

/--
:$\map {\dfrac \d {\d x} } {\dfrac 1 {2 a} \map \ln {\dfrac {a + x} {a - x} } } = \dfrac 1 {a^2 - x^2}$
where $\size x < a$.

Citation: {"source": "ProofWiki, \"Derivative of Inverse Hyperbolic Tangent of x over a/Corollary\"", "url": "https://proofwiki.org/wiki/Derivative_of_Inverse_Hyperbolic_Tangent_of_x_over_a/Corollary", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_19542_1cbb64b6b8 : ∀ (a x : ℝ), |x| < a → deriv (fun y : ℝ => (1 / (2 * a)) * Real.log ((a + y) / (a - y))) x = 1 / (a ^ 2 - x ^ 2) := by
  intro a x hx
  have hax : -a < x ∧ x < a := abs_lt.mp hx
  have ha : 0 < a := lt_of_le_of_lt (abs_nonneg x) hx
  have hnum : 0 < a + x := by linarith [hax.1]
  have hdenpos : 0 < a - x := by linarith [hax.2]
  have hden : a - x ≠ 0 := ne_of_gt hdenpos
  have hqpos : 0 < (a + x) / (a - x) := div_pos hnum hdenpos
  have hnumD : HasDerivAt (fun y : ℝ => a + y) 1 x := by
    convert (hasDerivAt_const x a).add (hasDerivAt_id x) using 1
    · ext y
      simp
    · ring
  have hdenD : HasDerivAt (fun y : ℝ => a - y) (-1) x := by
    convert (hasDerivAt_const x a).sub (hasDerivAt_id x) using 1
    · ext y
      simp
    · ring
  have hqD : HasDerivAt (fun y : ℝ => (a + y) / (a - y))
      ((1 * (a - x) - (a + x) * (-1)) / (a - x) ^ 2) x := by
    convert hnumD.div hdenD hden using 1
  have hlogD : HasDerivAt (Real.log ∘ (fun y : ℝ => (a + y) / (a - y)))
      (((a + x) / (a - x))⁻¹ *
        ((1 * (a - x) - (a + x) * (-1)) / (a - x) ^ 2)) x := by
    exact (Real.hasDerivAt_log (ne_of_gt hqpos)).comp x hqD
  have hfunD := hlogD.const_mul (1 / (2 * a))
  have htarget : a ^ 2 - x ^ 2 ≠ 0 := by
    nlinarith [mul_pos hdenpos hnum]
  calc
    deriv (fun y : ℝ => (1 / (2 * a)) * Real.log ((a + y) / (a - y))) x =
        (1 / (2 * a)) * (((a + x) / (a - x))⁻¹ *
          ((1 * (a - x) - (a + x) * (-1)) / (a - x) ^ 2)) := by
      simpa [Function.comp_def] using hfunD.deriv
    _ = 1 / (a ^ 2 - x ^ 2) := by
      field_simp [ne_of_gt ha, hden, ne_of_gt hnum, htarget]; ring
