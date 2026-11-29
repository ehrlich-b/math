module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Power of Tangent of a x by Square of Secant of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Power_of_Tangent_of_a_x_by_Square_of_Secant_of_a_x"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o822eplm.lean"], "exit": 0}, "proof_sha256": "5e1ac11ffe857e7f4f2c4049e1dc7075545b1dc7426542de77c8acdc1c49763f", "stored_at": "2026-11-24T12:00:45+00:00"}
-/

public section

/--
:$\displaystyle \int \tan^n a x \sec^2 a x \rd x = \frac {\tan^{n + 1} a x} {\paren {n + 1} a} + C$

Citation: {"source": "ProofWiki, \"Primitive of Power of Tangent of a x by Square of Secant of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Power_of_Tangent_of_a_x_by_Square_of_Secant_of_a_x", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9782_d8c69816f9 : ∀ (n : ℕ) (a x C : ℝ), a ≠ 0 → Real.cos (a * x) ≠ 0 → HasDerivAt (fun y : ℝ => Real.tan (a * y) ^ (n + 1) / (((n : ℝ) + 1) * a) + C) (Real.tan (a * x) ^ n * (1 / Real.cos (a * x) ^ 2)) x := by
  intro n a x C ha hcos
  have hlin : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa using (hasDerivAt_const_mul a)
  have htan : HasDerivAt (fun y : ℝ => Real.tan (a * y))
      (a / Real.cos (a * x) ^ 2) x := by
    have h := (Real.hasDerivAt_tan hcos).comp x hlin
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using h
  have hpow := htan.pow (n + 1)
  have h := (hpow.div_const (((n : ℝ) + 1) * a)).add_const C
  convert h using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp [ha, hcos]
