module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Linear Second Order ODE/x^2 y'' - 2 x y' + 2 y = 0/y(1) = 3, y'(1) = 5\"", "url": "https://proofwiki.org/wiki/Linear_Second_Order_ODE/x^2_y''_-_2_x_y'_+_2_y_=_0/y(1)_=_3,_y'(1)_=_5"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-m53p6gr1.lean"], "exit": 0}, "proof_sha256": "11a6fd2b6b834de24ff8d13ccc98432c6db8cf586fdf48f0a45e5a4de8af86f5", "stored_at": "2026-11-24T17:00:43+00:00"}
-/

public section

/--
The [[Definition:Second Order ODE|second order ODE]]:
:$(1): \quad x^2 y'' - 2 x y' + 2 y = 0$
with [[Definition:Initial Condition|initial conditions]]:
:$\map y 1 = 3$
:$\map {y'} 1 = 5$
has the [[Definition:Particular Solution of Differential Equation|particular solution]]:
:$y = x + 2 x^2$

Citation: {"source": "ProofWiki, \"Linear Second Order ODE/x^2 y'' - 2 x y' + 2 y = 0/y(1) = 3, y'(1) = 5\"", "url": "https://proofwiki.org/wiki/Linear_Second_Order_ODE/x^2_y''_-_2_x_y'_+_2_y_=_0/y(1)_=_3,_y'(1)_=_5", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11742_73d8f523c1 : ∃ y : ℝ → ℝ,
    y = (fun x : ℝ => x + 2 * x ^ 2) ∧
    (∀ x : ℝ, x ^ 2 * deriv (deriv y) x - 2 * x * deriv y x + 2 * y x = 0) ∧
    y 1 = 3 ∧ deriv y 1 = 5 := by
  have hfirst : ∀ x, deriv (fun z : ℝ => z + 2 * z ^ 2) x = 1 + 4 * x := by
    intro x
    have h : HasDerivAt (fun z : ℝ => z + 2 * z ^ 2) (1 + 4 * x) x := by
      convert (hasDerivAt_id x).add (((hasDerivAt_id x).pow 2).const_mul 2) using 1
      all_goals norm_num
      all_goals ring
      funext z
      rfl
    exact h.deriv
  have hfun : deriv (fun z : ℝ => z + 2 * z ^ 2) = fun z => 1 + 4 * z := funext hfirst
  have hsecond : ∀ x, deriv (deriv (fun z : ℝ => z + 2 * z ^ 2)) x = 4 := by
    intro x
    rw [hfun]
    have h : HasDerivAt (fun z : ℝ => 1 + 4 * z) 4 x := by
      convert (hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul 4) using 1
      all_goals norm_num
      funext z
      simp [mul_comm]
    exact h.deriv
  refine ⟨fun x => x + 2 * x ^ 2, rfl, ?_, ?_, ?_⟩
  · intro x
    rw [hsecond x, hfirst x]
    ring
  · norm_num
  · rw [hfirst]
    norm_num
