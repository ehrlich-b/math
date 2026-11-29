module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"First Order ODE/y' + y = 0\"", "url": "https://proofwiki.org/wiki/First_Order_ODE/y'_+_y_=_0"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-tp_yz0ix.lean"], "exit": 0}, "proof_sha256": "d19e371c8e2e39b665b2c3af330c081fa56895ec53dc43e3125ecc536237aaff", "stored_at": "2026-11-24T14:00:37+00:00"}
-/

public section

/--
The [[Definition:First Order ODE|first order ODE]]:
:$\dfrac {\d y} {\d x} + y = 0$
has the [[Definition:General Solution of Differential Equation|general solution]]:
:$y = C e^{-x}$
where $C$ is an [[Definition:Arbitrary Constant|arbitrary constant]].

Citation: {"source": "ProofWiki, \"First Order ODE/y' + y = 0\"", "url": "https://proofwiki.org/wiki/First_Order_ODE/y'_+_y_=_0", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18958_0aadfe5168 : ∀ y : ℝ → ℝ, (∀ x : ℝ, HasDerivAt y (-(y x)) x) ↔ ∃ C : ℝ, ∀ x : ℝ, y x = C * Real.exp (-x) := by
  intro y
  constructor
  · intro hy
    let f : ℝ → ℝ := fun x => y x * Real.exp x
    have hf : ∀ x, HasDerivAt f 0 x := by
      intro x
      convert (hy x).mul (Real.hasDerivAt_exp x) using 1
      ring
    have hfd : Differentiable ℝ f := fun x => (hf x).differentiableAt
    have hder : ∀ x, deriv f x = 0 := fun x => (hf x).deriv
    refine ⟨y 0, ?_⟩
    intro x
    have hconst := is_const_of_deriv_eq_zero hfd hder x 0
    have hval : y x * Real.exp x = y 0 := by simpa [f] using hconst
    calc
      y x = y x * (Real.exp x * Real.exp (-x)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = (y x * Real.exp x) * Real.exp (-x) := by ring
      _ = y 0 * Real.exp (-x) := by rw [hval]
  · rintro ⟨C, h⟩ x
    have hfun : y = fun z => C * Real.exp (-z) := funext h
    rw [hfun]
    have hd : HasDerivAt (fun z : ℝ => C * Real.exp (-z)) (-(C * Real.exp (-x))) x := by
      convert ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_mul C using 1
      · ext z
        rfl
      · ring
    simpa using hd
