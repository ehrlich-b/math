module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Linear Second Order ODE/x^2 y'' - 2 x y' + 2 y = 0\"", "url": "https://proofwiki.org/wiki/Linear_Second_Order_ODE/x^2_y''_-_2_x_y'_+_2_y_=_0"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-aiuzisbw.lean"], "exit": 0}, "proof_sha256": "9e54de02ac7a7265629a607d8ee028ef68299000990498f3a2b52d08d93caf65", "stored_at": "2026-11-24T12:00:32+00:00"}
-/

public section

/--
The [[Definition:Second Order ODE|second order ODE]]:
:$(1): \quad x^2 y'' - 2 x y' + 2 y = 0$
has the [[Definition:General Solution|general solution]]:
:$y = C_1 x + C_2 x^2$
on any [[Definition:Closed Real Interval|closed real interval]] which does not contain $0$.

Citation: {"source": "ProofWiki, \"Linear Second Order ODE/x^2 y'' - 2 x y' + 2 y = 0\"", "url": "https://proofwiki.org/wiki/Linear_Second_Order_ODE/x^2_y''_-_2_x_y'_+_2_y_=_0", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11741_994814ce02 : ∀ (a b : ℝ) (y : ℝ → ℝ),
      0 ∉ Set.Icc a b →
      ((∃ dy ddy : ℝ → ℝ, ∀ x ∈ Set.Icc a b,
          HasDerivWithinAt y (dy x) (Set.Icc a b) x ∧
          HasDerivWithinAt dy (ddy x) (Set.Icc a b) x ∧
          x ^ 2 * ddy x - 2 * x * dy x + 2 * y x = 0) ↔
        ∃ C₁ C₂ : ℝ, ∀ x ∈ Set.Icc a b, y x = C₁ * x + C₂ * x ^ 2) := by
  intro a b y hzero
  constructor
  · rintro ⟨dy, ddy, hderiv⟩
    by_cases hab : a ≤ b
    · let s : Set ℝ := Set.Icc a b
      let u : ℝ → ℝ := y / id
      let q : ℝ → ℝ := (fun t => t * dy t - y t) / (fun t => t ^ 2)
      have hq : ∀ x ∈ s, HasDerivWithinAt q 0 s x := by
        intro x hx
        change x ∈ Set.Icc a b at hx
        have hx0 : x ≠ 0 := by
          intro h
          apply hzero
          simpa [h] using hx
        rcases hderiv x hx with ⟨hy, hdy, heq⟩
        have hn : HasDerivWithinAt (fun t => t * dy t - y t) (x * ddy x) s x := by
          convert ((hasDerivWithinAt_id x s).mul hdy).sub hy using 1
          · ext t
            rfl
          · dsimp
            ring
        have hd : HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * x) s x := by
          convert (hasDerivWithinAt_id x s).pow 2 using 1
          · ext t
            rfl
          · simp
        have hh := hn.div hd (pow_ne_zero 2 hx0)
        have hnum : x * ddy x * x ^ 2 - (x * dy x - y x) * (2 * x) = 0 := by
          calc
            x * ddy x * x ^ 2 - (x * dy x - y x) * (2 * x) =
                x * (x ^ 2 * ddy x - 2 * x * dy x + 2 * y x) := by ring
            _ = 0 := by rw [heq]; ring
        have hcoef :
            (x * ddy x * x ^ 2 - (x * dy x - y x) * (2 * x)) / (x ^ 2) ^ 2 = 0 := by
          rw [hnum]
          simp
        rw [hcoef] at hh
        exact hh
      have hqcont : ContinuousOn q s := fun x hx => (hq x hx).continuousWithinAt
      have hqright : ∀ x ∈ Set.Ico a b, HasDerivWithinAt q 0 (Set.Ici x) x := by
        intro x hx
        exact (hq x (Set.Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hx)
      have hqconst := constant_of_has_deriv_right_zero (f := q) hqcont hqright
      have hu : ∀ x ∈ s, HasDerivWithinAt u (q x) s x := by
        intro x hx
        change x ∈ Set.Icc a b at hx
        have hx0 : x ≠ 0 := by
          intro h
          apply hzero
          simpa [h] using hx
        rcases hderiv x hx with ⟨hy, hdy, heq⟩
        have hh := hy.div (hasDerivWithinAt_id x s) hx0
        simpa [u, q, mul_comm] using hh
      let v : ℝ → ℝ := u - fun x => q a * x
      have hv : ∀ x ∈ s, HasDerivWithinAt v 0 s x := by
        intro x hx
        have h := (hu x hx).sub ((hasDerivWithinAt_id x s).const_mul (q a))
        rw [hqconst x hx] at h
        simpa [v] using h
      have hvcont : ContinuousOn v s := fun x hx => (hv x hx).continuousWithinAt
      have hvright : ∀ x ∈ Set.Ico a b, HasDerivWithinAt v 0 (Set.Ici x) x := by
        intro x hx
        exact (hv x (Set.Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hx)
      have hvconst := constant_of_has_deriv_right_zero (f := v) hvcont hvright
      refine ⟨v a, q a, ?_⟩
      intro x hx
      have hx0 : x ≠ 0 := by
        intro h
        apply hzero
        simpa [h] using hx
      have hvx := hvconst x hx
      have hux : u x = v a + q a * x := by
        dsimp [v] at hvx ⊢
        linarith
      calc
        y x = x * u x := by
          dsimp [u]
          field_simp
        _ = x * (v a + q a * x) := by rw [hux]
        _ = v a * x + q a * x ^ 2 := by ring
    · refine ⟨0, 0, ?_⟩
      intro x hx
      exact (hab (hx.1.trans hx.2)).elim
  · rintro ⟨C₁, C₂, hsol⟩
    by_cases hab : a ≤ b
    · let s : Set ℝ := Set.Icc a b
      let p : ℝ → ℝ := fun x => C₁ * x + C₂ * x ^ 2
      refine ⟨(fun x => C₁ + 2 * C₂ * x), (fun _ => 2 * C₂), ?_⟩
      intro x hx
      have hp : HasDerivWithinAt p (C₁ + 2 * C₂ * x) s x := by
        have h1 := (hasDerivWithinAt_id x s).const_mul C₁
        have h2 := ((hasDerivWithinAt_id x s).pow 2).const_mul C₂
        convert h1.add h2 using 1
        · ext t
          dsimp [p]
        · dsimp
          ring
      have hfirst : HasDerivWithinAt y (C₁ + 2 * C₂ * x) s x :=
        hp.congr (fun z hz => hsol z hz) (hsol x hx)
      have hsecond :
          HasDerivWithinAt (fun t => C₁ + 2 * C₂ * t) (2 * C₂) s x := by
        have h1 := hasDerivWithinAt_const x s C₁
        have h2 := (hasDerivWithinAt_id x s).const_mul (2 * C₂)
        convert h1.add h2 using 1
        · ext t
          rfl
        · ring
      refine ⟨hfirst, ?_, ?_⟩
      · exact hsecond
      · rw [hsol x hx]
        ring
    · refine ⟨(fun _ => 0), (fun _ => 0), ?_⟩
      intro x hx
      exact (hab (hx.1.trans hx.2)).elim
