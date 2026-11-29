module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Quadruple Angle Formulas/Hyperbolic Tangent\"", "url": "https://proofwiki.org/wiki/Quadruple_Angle_Formulas/Hyperbolic_Tangent"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-gusobrw4.lean"], "exit": 0}, "proof_sha256": "8f35b48e47295178fa8e85f275894b14bbba2fd5e1c21541fbf1ff949ec603cd", "stored_at": "2026-11-24T13:00:35+00:00"}
-/

public section

/--
: $\tanh \left({4 x}\right) = \dfrac {4 \tanh x + 4 \tanh^3 x} {1 + 6 \tanh^2 x + \tanh^4 x}$

Citation: {"source": "ProofWiki, \"Quadruple Angle Formulas/Hyperbolic Tangent\"", "url": "https://proofwiki.org/wiki/Quadruple_Angle_Formulas/Hyperbolic_Tangent", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8732_1a18190006 : ∀ x : ℝ, Real.tanh (4 * x) = (4 * Real.tanh x + 4 * (Real.tanh x) ^ 3) / (1 + 6 * (Real.tanh x) ^ 2 + (Real.tanh x) ^ 4) := by
  intro x
  have harg : 4 * x = 2 * (2 * x) := by ring
  have hs2 : Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x :=
    Real.sinh_two_mul x
  have hc2 : Real.cosh (2 * x) = Real.cosh x ^ 2 + Real.sinh x ^ 2 :=
    Real.cosh_two_mul x
  have hs4 : Real.sinh (4 * x) =
      4 * Real.sinh x * Real.cosh x * (Real.sinh x ^ 2 + Real.cosh x ^ 2) := by
    rw [harg, Real.sinh_two_mul, hs2, hc2]
    ring
  have hc4 : Real.cosh (4 * x) =
      Real.sinh x ^ 4 + 6 * Real.sinh x ^ 2 * Real.cosh x ^ 2 + Real.cosh x ^ 4 := by
    rw [harg, Real.cosh_two_mul, hs2, hc2]
    ring
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hp : Real.sinh x ^ 4 + 6 * Real.sinh x ^ 2 * Real.cosh x ^ 2 + Real.cosh x ^ 4 ≠ 0 := by
    rw [← hc4]
    exact (Real.cosh_pos (4 * x)).ne'
  have hd : 1 + 6 * (Real.sinh x / Real.cosh x) ^ 2 +
      (Real.sinh x / Real.cosh x) ^ 4 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, hs4, hc4]
  field_simp [hc, hp, hd]
  ring
