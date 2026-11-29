module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Reciprocal of x squared by x cubed plus a cubed/Lemma\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_x_squared_by_x_cubed_plus_a_cubed/Lemma"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-lcs5mq5k.lean"], "exit": 0}, "proof_sha256": "afc6b2614bdf2e47fa17a6f7c5267c16694e404ed2561f033e0b7e69e2d8a48f", "stored_at": "2026-11-24T14:00:28+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {\mathrm d x} {x^2 \left({x^3 + a^3}\right)} = \frac {-1} {a^3 x} - \frac 1 {a^3} \int \frac {x \ \mathrm d x} {\left({x^3 + a^3}\right)}$

Citation: {"source": "ProofWiki, \"Primitive of Reciprocal of x squared by x cubed plus a cubed/Lemma\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_x_squared_by_x_cubed_plus_a_cubed/Lemma", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9676_0c459ce4e9 : ∀ (a : ℝ) (f : ℝ → ℝ) (x : ℝ), a ≠ 0 → x ≠ 0 → x ^ 3 + a ^ 3 ≠ 0 → HasDerivAt f (x / (x ^ 3 + a ^ 3)) x → HasDerivAt (fun t => -1 / (a ^ 3 * t) - 1 / a ^ 3 * f t) (1 / (x ^ 2 * (x ^ 3 + a ^ 3))) x := by
  intro a f x ha hx hsum hf
  have ha3 : a ^ 3 ≠ 0 := pow_ne_zero 3 ha
  have hprod : a ^ 3 * x ≠ 0 := mul_ne_zero ha3 hx
  have hnum : HasDerivAt (fun _ : ℝ => (-1 : ℝ)) (0 : ℝ) x := hasDerivAt_const x _
  have hden : HasDerivAt (fun t : ℝ => a ^ 3 * t) (a ^ 3) x := by
    simpa using (hasDerivAt_id x).const_mul (a ^ 3)
  have hfirst := hnum.div hden hprod
  have hsecond := hf.const_mul (1 / a ^ 3)
  convert hfirst.sub hsecond using 1; field_simp [ha3, hx, hsum]; ring
