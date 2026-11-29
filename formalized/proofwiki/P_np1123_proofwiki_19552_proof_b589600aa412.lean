module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Reciprocal of a squared minus x squared/Logarithm Form 1/size of x less than a\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_a_squared_minus_x_squared/Logarithm_Form_1/size_of_x_less_than_a"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-0apjmsm_.lean"], "exit": 0}, "proof_sha256": "b589600aa4124719e4bfe4daa1ecb8cdbd7a1188b8b01f98312d04d9ba135239", "stored_at": "2026-11-24T15:00:57+00:00"}
-/

public section

/--
Let $\size x < a$.
Then:
:$\displaystyle \int \frac {\d x} {a^2 - x^2} = \dfrac 1 {2 a} \map \ln {\dfrac {a + x} {a - x} } + C$

Citation: {"source": "ProofWiki, \"Primitive of Reciprocal of a squared minus x squared/Logarithm Form 1/size of x less than a\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_a_squared_minus_x_squared/Logarithm_Form_1/size_of_x_less_than_a", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_19552_ab4b670090 : ∀ (a x C : ℝ), |x| < a → HasDerivAt (fun y : ℝ => (1 / (2 * a)) * Real.log ((a + y) / (a - y)) + C) (1 / (a ^ 2 - x ^ 2)) x := by
  intro a x C h
  have hbounds := abs_lt.mp h
  have hplus : 0 < a + x := by linarith
  have hminus : 0 < a - x := by linarith
  have ha : a ≠ 0 := ne_of_gt (lt_of_le_of_lt (abs_nonneg x) h)
  have hnum : HasDerivAt (fun y : ℝ => a + y) 1 x := by
    simpa using (hasDerivAt_id x).const_add a
  have hden : HasDerivAt (fun y : ℝ => a - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub a
  have hquot : HasDerivAt (fun y : ℝ => (a + y) / (a - y))
      ((a - x - (a + x) * (-1)) / (a - x) ^ 2) x := by
    convert hnum.div hden (ne_of_gt hminus) using 1
    ring
  have hden2 : a ^ 2 - x ^ 2 ≠ 0 := by
    have hp : 0 < (a - x) * (a + x) := mul_pos hminus hplus
    have heq : a ^ 2 - x ^ 2 = (a - x) * (a + x) := by ring
    rw [heq]
    exact ne_of_gt hp
  have hquot0 : (a + x) / (a - x) ≠ 0 :=
    div_ne_zero (ne_of_gt hplus) (ne_of_gt hminus)
  have hlog := (Real.hasDerivAt_log hquot0).comp x hquot
  have hresult := (hlog.const_mul (1 / (2 * a))).add_const C
  convert hresult using 1
  · ext y
    rfl
  · field_simp [ha, hden2, ne_of_gt hplus, ne_of_gt hminus]
    ; ring
