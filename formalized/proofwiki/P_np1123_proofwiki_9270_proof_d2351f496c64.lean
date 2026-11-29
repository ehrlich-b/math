module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of x over a x + b cubed\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_over_a_x_+_b_cubed"}
Model: gpt-6-luna
Run ID: chunk-1124-084435-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-dz8sjawr.lean"], "exit": 0}, "proof_sha256": "d2351f496c646fa8a1cb20c8d685fbcb99c86f3e60f66938a0d854e9e53fc54a", "stored_at": "2026-11-24T15:00:51+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {x \ \mathrm d x} {\left({a x + b}\right)^3} = \frac {-1} {a^2 \left({a x + b}\right)} + \frac b {2 a^2 \left({a x + b}\right)^2} + C$

Citation: {"source": "ProofWiki, \"Primitive of x over a x + b cubed\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_over_a_x_+_b_cubed", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9270_da353927b0 : ∀ (a b C x : ℝ), a ≠ 0 → a * x + b ≠ 0 → HasDerivAt (fun x : ℝ => -1 / (a ^ 2 * (a * x + b)) + b / (2 * a ^ 2 * (a * x + b) ^ 2) + C) (x / (a * x + b) ^ 3) x := by
  intro a b C x ha hne
  have hy : HasDerivAt (fun t : ℝ => a * t + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hd1 : HasDerivAt (fun t : ℝ => a ^ 2 * (a * t + b)) (a ^ 2 * a) x := by
    exact hy.const_mul (a ^ 2)
  have hp : HasDerivAt (fun t : ℝ => (a * t + b) ^ 2) (2 * (a * x + b) * a) x := by
    convert hy.pow 2 using 1; norm_num
  have hd2 : HasDerivAt (fun t : ℝ => 2 * a ^ 2 * (a * t + b) ^ 2)
      ((2 * a ^ 2) * (2 * (a * x + b) * a)) x := by
    simpa using hp.const_mul (2 * a ^ 2)
  have h1 : HasDerivAt (fun t : ℝ => -1 / (a ^ 2 * (a * t + b)))
      ((0 * (a ^ 2 * (a * x + b)) - (-1) * (a ^ 2 * a)) /
        (a ^ 2 * (a * x + b)) ^ 2) x := by
    exact (hasDerivAt_const x (-1 : ℝ)).div hd1
      (mul_ne_zero (pow_ne_zero 2 ha) hne)
  have h2 : HasDerivAt (fun t : ℝ => b / (2 * a ^ 2 * (a * t + b) ^ 2))
      ((0 * (2 * a ^ 2 * (a * x + b) ^ 2) -
        b * ((2 * a ^ 2) * (2 * (a * x + b) * a))) /
        (2 * a ^ 2 * (a * x + b) ^ 2) ^ 2) x := by
    exact (hasDerivAt_const x b).div hd2
      (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 ha))
        (pow_ne_zero 2 hne))
  convert (h1.add h2).add_const C using 1
  field_simp [ha, hne]
  ring
