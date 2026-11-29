module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of x by Square of Hyperbolic Sine of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_by_Square_of_Hyperbolic_Sine_of_a_x"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-je9uozaq.lean"], "exit": 0}, "proof_sha256": "0a495b211994e10dc117d3888258008fc4259e08a28c7fcf4d0a26dce4d31f18", "stored_at": "2026-11-24T15:01:21+00:00"}
-/

public section

/--
:$\ds \int x \sinh^2 a x \rd x = \dfrac {x \sinh 2 a x} {4 a} - \frac {\cosh 2 a x} {8 a^2} - \frac {x^2} 4 + C$

Citation: {"source": "ProofWiki, \"Primitive of x by Square of Hyperbolic Sine of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_by_Square_of_Hyperbolic_Sine_of_a_x", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9929_ad7355d44c : ∀ (a x C : ℝ), a ≠ 0 →
    deriv (fun t : ℝ =>
      t * Real.sinh (2 * a * t) / (4 * a) -
        Real.cosh (2 * a * t) / (8 * a ^ 2) - t ^ 2 / 4 + C) x =
      x * (Real.sinh (a * x)) ^ 2 := by
  intro a x C ha
  simp (disch := fun_prop)
  rw [show 2 * a * x = 2 * (a * x) by ring, Real.cosh_two_mul, Real.cosh_sq]
  field_simp [ha]
  ring
