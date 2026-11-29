module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Inverse of Strictly Increasing Concave Real Function is Convex\"", "url": "https://proofwiki.org/wiki/Inverse_of_Strictly_Increasing_Concave_Real_Function_is_Convex"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-m8uhutri.lean"], "exit": 0}, "proof_sha256": "ccc80d1d699c0bd9afed18501fe1163da71a718218f4cdadd433a76c7cff5f41", "stored_at": "2026-11-24T16:00:58+00:00"}
-/

public section

/--
Let $f$ be a [[Definition:Real Function|real function]] which is [[Definition:Concave Real Function|concave]] on the [[Definition:Open Real Interval|open interval]] $I$.
Let $J = f \sqbrk I$.
If $f$ is [[Definition:Strictly Increasing Real Function|strictly increasing]] on $I$, then $f^{-1}$ is [[Definition:Concave Real Function|convex]] on $J$.

Citation: {"source": "ProofWiki, \"Inverse of Strictly Increasing Concave Real Function is Convex\"", "url": "https://proofwiki.org/wiki/Inverse_of_Strictly_Increasing_Concave_Real_Function_is_Convex", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9087_3030f507fc : ∀ (f : ℝ → ℝ) (I : Set ℝ), IsOpen I → Set.OrdConnected I → ConcaveOn ℝ I f → StrictMonoOn f I → ConvexOn ℝ (f '' I) (fun y : ℝ => @dite ℝ (∃ x : ℝ, x ∈ I ∧ f x = y) (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)) := by
  classical
  intro f I hIopen hIord hconc hmono
  let g : ℝ → ℝ := fun y => @dite ℝ (∃ x : ℝ, x ∈ I ∧ f x = y)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)
  have hIpre : IsPreconnected I :=
    (Real.convex_iff_isPreconnected).mp hIord.convex
  have himagepre : IsPreconnected (f '' I) :=
    hIpre.image f (hconc.continuousOn hIopen)
  have himageconv : Convex ℝ (f '' I) :=
    (Real.convex_iff_isPreconnected).mpr himagepre
  have hg_spec {y : ℝ} (hy : y ∈ f '' I) : g y ∈ I ∧ f (g y) = y := by
    obtain ⟨x, hx, rfl⟩ := hy
    have h : ∃ z : ℝ, z ∈ I ∧ f z = f x := ⟨x, hx, rfl⟩
    simpa only [g, dite_eq_left h] using Classical.choose_spec h
  change ConvexOn ℝ (f '' I) g
  refine ⟨himageconv, ?_⟩
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  have h₁ := hg_spec hy₁
  have h₂ := hg_spec hy₂
  have hy : a • y₁ + b • y₂ ∈ f '' I :=
    (convex_iff_add_mem.mp himageconv) hy₁ hy₂ ha hb hab
  have h₃ := hg_spec hy
  have hz : a • g y₁ + b • g y₂ ∈ I :=
    (convex_iff_add_mem.mp hconc.1) h₁.1 h₂.1 ha hb hab
  have hconcineq : a • y₁ + b • y₂ ≤ f (a • g y₁ + b • g y₂) := by
    simpa [h₁.2, h₂.2] using hconc.2 h₁.1 h₂.1 ha hb hab
  exact (hmono.le_iff_le h₃.1 hz).mp (by rw [h₃.2]; exact hconcineq)
