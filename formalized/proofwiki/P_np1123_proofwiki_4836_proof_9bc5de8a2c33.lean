module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Derivative of Absolute Value Function\"", "url": "https://proofwiki.org/wiki/Derivative_of_Absolute_Value_Function"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4ycfafjo.lean"], "exit": 0}, "proof_sha256": "9bc5de8a2c334a4c2f2c9b04123aaf09e95b8ab0f7056205890b4668201d18f5", "stored_at": "2026-11-24T16:00:55+00:00"}
-/

public section

/--
Let $\size x$ be the [[Definition:Absolute Value|absolute value]] of $x$ for [[Definition:Real Number|real]] $x$.
Then:
:$\dfrac \d {\d x} \size x = \dfrac x {\size x}$
for $x \ne 0$.
At $x = 0$, $\size x$ is not [[Definition:Differentiable Real Function at Point|differentiable]].

Citation: {"source": "ProofWiki, \"Derivative of Absolute Value Function\"", "url": "https://proofwiki.org/wiki/Derivative_of_Absolute_Value_Function", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4836_accfe36f7b : (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun y : ℝ => |y|) (x / |x|) x) ∧ ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
  constructor
  · intro x hx
    rcases hx.lt_or_gt with h | h
    · convert hasDerivAt_abs_neg h using 1
      rw [abs_of_neg h]
      field_simp
    · convert hasDerivAt_abs_pos h using 1
      rw [abs_of_pos h]
      field_simp
  · exact not_differentiableAt_abs_zero
