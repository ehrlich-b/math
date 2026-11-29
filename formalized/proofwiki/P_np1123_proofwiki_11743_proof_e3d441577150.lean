module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Linear Second Order ODE/y'' - 3 y' + 2 y = 0\"", "url": "https://proofwiki.org/wiki/Linear_Second_Order_ODE/y''_-_3_y'_+_2_y_=_0"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-aol1v2ic.lean"], "exit": 0}, "proof_sha256": "e3d4415771503a396cdb103e3bde55d0a85d4ac7baa65e047c522ed5c1a2786f", "stored_at": "2026-11-24T13:00:33+00:00"}
-/

public section

/--
The [[Definition:Second Order ODE|second order ODE]]:
:$(1): \quad y'' - 3 y' + 2 y = 0$
has the [[Definition:General Solution|general solution]]:
:$y = C_1 e^x + C_2 e^{2 x}$

Citation: {"source": "ProofWiki, \"Linear Second Order ODE/y'' - 3 y' + 2 y = 0\"", "url": "https://proofwiki.org/wiki/Linear_Second_Order_ODE/y''_-_3_y'_+_2_y_=_0", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11743_e37ac1bc6b : ∀ y : ℝ → ℝ, ContDiff ℝ 2 y → ((∀ x : ℝ, deriv (deriv y) x - 3 * deriv y x + 2 * y x = 0) ↔ ∃ C₁ C₂ : ℝ, ∀ x : ℝ, y x = C₁ * Real.exp x + C₂ * Real.exp (2 * x)) := by
  intro y hy
  constructor
  · intro hODE
    let v : ℝ → ℝ := fun x => deriv y x - 2 * y x
    let g : ℝ → ℝ := fun x => v x * Real.exp (-x)
    have hyD : Differentiable ℝ y := hy.differentiable (by norm_num)
    have hyDD : Differentiable ℝ (deriv y) := hy.differentiable_deriv_two
    have hvD : Differentiable ℝ v := by
      dsimp [v]
      fun_prop
    have hgD : Differentiable ℝ g := by
      dsimp [g]
      fun_prop
    have hv' (x : ℝ) : deriv v x = deriv (deriv y) x - 2 * deriv y x := by
      dsimp [v]
      change deriv ((deriv y) - (fun z : ℝ => 2 * y z)) x = _
      rw [deriv_sub (hyDD x) (by fun_prop), deriv_const_mul 2 (hyD x)]
    have hvODE (x : ℝ) : deriv v x = v x := by
      rw [hv']
      dsimp [v]
      linarith [hODE x]
    have hg' (x : ℝ) : deriv g x = 0 := by
      dsimp [g]
      change deriv (v * (fun z : ℝ => Real.exp (-z))) x = 0
      rw [deriv_mul (hvD x) (by fun_prop)]
      rw [hvODE x]
      have hneg : deriv (fun z : ℝ => Real.exp (-z)) x = -Real.exp (-x) := by
        rw [deriv_exp (by fun_prop), deriv_neg'']
        ring
      rw [hneg]
      ring
    have hgconst (x : ℝ) : g x = g 0 :=
      is_const_of_deriv_eq_zero hgD hg' x 0
    let A : ℝ := deriv y 0 - 2 * y 0
    have hvEq (x : ℝ) : v x = A * Real.exp x := by
      have hc := hgconst x
      dsimp [g, A] at hc ⊢
      have hc0 : v 0 * Real.exp (-0) = A := by simp [v, A]
      calc
        v x = (v x * (Real.exp (-x) * Real.exp x)) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = A * Real.exp x := by rw [← mul_assoc, hc, hc0]
    let q : ℝ → ℝ := fun x => y x * Real.exp (-2 * x) + A * Real.exp (-x)
    have hqD : Differentiable ℝ q := by
      dsimp [q]
      fun_prop
    have hqLeftD : Differentiable ℝ (fun x : ℝ => y x * Real.exp (-2 * x)) := by
      fun_prop
    have hqRightD : Differentiable ℝ (fun x : ℝ => A * Real.exp (-x)) := by
      fun_prop
    have hq' (x : ℝ) : deriv q x = 0 := by
      dsimp [q]
      change deriv ((fun z : ℝ => y z * Real.exp (-2 * z)) +
        (fun z : ℝ => A * Real.exp (-z))) x = 0
      rw [deriv_add (hqLeftD x) (hqRightD x)]
      change deriv (y * (fun z : ℝ => Real.exp (-2 * z))) x +
        deriv (fun z : ℝ => A * Real.exp (-z)) x = 0
      rw [deriv_mul (hyD x) (by fun_prop)]
      rw [deriv_const_mul A (by fun_prop)]
      have hexp2 : deriv (fun z : ℝ => Real.exp (-2 * z)) x =
          Real.exp (-2 * x) * (-2) := by
        rw [deriv_exp (by fun_prop)]
        simp only [deriv_const_mul_id]
      have hexp1 : deriv (fun z : ℝ => Real.exp (-z)) x = -Real.exp (-x) := by
        rw [deriv_exp (by fun_prop), deriv_neg'']
        ring
      rw [hexp2, hexp1]
      have hvEq' : deriv y x - 2 * y x = A * Real.exp x := by
        simpa [v] using hvEq x
      have hprod : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
        rw [← Real.exp_add, show x + (-2 * x) = -x by ring]
      calc
        deriv y x * Real.exp (-2 * x) + y x * (Real.exp (-2 * x) * (-2)) +
            A * (-Real.exp (-x)) =
            (deriv y x - 2 * y x) * Real.exp (-2 * x) - A * Real.exp (-x) := by ring
        _ = (A * Real.exp x) * Real.exp (-2 * x) - A * Real.exp (-x) := by rw [hvEq']
        _ = 0 := by rw [show (A * Real.exp x) * Real.exp (-2 * x) =
            A * (Real.exp x * Real.exp (-2 * x)) by ring, hprod]; ring
    have hqconst (x : ℝ) : q x = q 0 :=
      is_const_of_deriv_eq_zero hqD hq' x 0
    refine ⟨-A, y 0 + A, ?_⟩
    intro x
    have hc := hqconst x
    dsimp [q] at hc
    have hc' : y x * Real.exp (-2 * x) + A * Real.exp (-x) = y 0 + A := by
      simpa using hc
    have hcore : y x * Real.exp (-2 * x) = y 0 + A - A * Real.exp (-x) := by
      linarith [hc']
    have hxexp : Real.exp (2 * x) * Real.exp (-2 * x) = 1 := by
      rw [← Real.exp_add, show 2 * x + (-2 * x) = 0 by ring, Real.exp_zero]
    calc
      y x = y x * (Real.exp (-2 * x) * Real.exp (2 * x)) := by
        rw [mul_comm (Real.exp (-2 * x)) (Real.exp (2 * x)), hxexp, mul_one]
      _ = ((y x * Real.exp (-2 * x)) * Real.exp (2 * x)) := by ring
      _ = ((y 0 + A) - A * Real.exp (-x)) * Real.exp (2 * x) := by rw [hcore]
      _ = (-A) * Real.exp x + (y 0 + A) * Real.exp (2 * x) := by
        calc
          ((y 0 + A) - A * Real.exp (-x)) * Real.exp (2 * x) =
              (y 0 + A) * Real.exp (2 * x) - A * (Real.exp (-x) * Real.exp (2 * x)) := by ring
          _ = (y 0 + A) * Real.exp (2 * x) - A * Real.exp x := by
            rw [← Real.exp_add, show -x + 2 * x = x by ring]
          _ = (-A) * Real.exp x + (y 0 + A) * Real.exp (2 * x) := by ring
  · rintro ⟨C₁, C₂, hsol⟩ x
    let f : ℝ → ℝ := fun x => C₁ * Real.exp x + C₂ * Real.exp (2 * x)
    have hyEq : y = f := funext hsol
    have hExp (x : ℝ) : deriv (fun z : ℝ => Real.exp z) x = Real.exp x := by
      change deriv (fun z : ℝ => Real.exp (id z)) x = _
      rw [deriv_exp differentiableAt_id]
      change Real.exp x * deriv (fun z : ℝ => z) x = _
      rw [deriv_id'']
      ring
    have hExp2 (x : ℝ) : deriv (fun z : ℝ => Real.exp (2 * z)) x =
        Real.exp (2 * x) * 2 := by
      change deriv (fun z : ℝ => Real.exp (2 * id z)) x = _
      rw [deriv_exp (differentiableAt_id.const_mul 2)]
      change Real.exp (2 * x) * deriv (fun z : ℝ => 2 * z) x = _
      rw [deriv_const_mul_id]
    have hf1 (x : ℝ) : deriv f x = C₁ * Real.exp x + C₂ * (Real.exp (2 * x) * 2) := by
      dsimp [f]
      change deriv ((fun z : ℝ => C₁ * Real.exp z) +
        (fun z : ℝ => C₂ * Real.exp (2 * z))) x = _
      rw [deriv_add (by fun_prop) (by fun_prop)]
      rw [deriv_const_mul C₁ (by fun_prop), deriv_const_mul C₂ (by fun_prop)]
      rw [hExp x, hExp2 x]
    have hfun1 : deriv f = fun x => C₁ * Real.exp x + C₂ * (Real.exp (2 * x) * 2) :=
      funext hf1
    have hf2 (x : ℝ) : deriv (deriv f) x = C₁ * Real.exp x +
        C₂ * ((Real.exp (2 * x) * 2) * 2) := by
      rw [hfun1]
      change deriv ((fun z : ℝ => C₁ * Real.exp z) +
        (fun z : ℝ => C₂ * (Real.exp (2 * z) * 2))) x = _
      rw [deriv_add (by fun_prop) (by fun_prop)]
      rw [deriv_const_mul C₁ (by fun_prop), deriv_const_mul C₂ (by fun_prop)]
      rw [deriv_mul_const_field 2, hExp2 x]
      rw [hExp x]
    have hfun2 : deriv (deriv f) = fun x => C₁ * Real.exp x +
        C₂ * ((Real.exp (2 * x) * 2) * 2) := funext hf2
    rw [hyEq, hfun2, hfun1]
    ring
