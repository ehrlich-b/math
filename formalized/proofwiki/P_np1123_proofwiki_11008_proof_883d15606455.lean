module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Projection on Real Euclidean Plane is not Closed Mapping\"", "url": "https://proofwiki.org/wiki/Projection_on_Real_Euclidean_Plane_is_not_Closed_Mapping"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7rdjgdjs.lean"], "exit": 0}, "proof_sha256": "883d156064558a75a7fd4cdaee62f9e02f940e640a365960bb0ef493e46850c3", "stored_at": "2026-11-24T16:01:00+00:00"}
-/

public section

/--
Let $\struct {\R^2, d}$ be the [[Definition:Real Number Plane with Euclidean Topology|real number plane with the usual (Euclidean) topology]].
Let $\rho: \R^2 \to \R$ be the [[Definition:First Projection|first projection]] on $\R^2$ defined as:
:$\forall \tuple {x, y} \in \R^2: \map \rho {x, y} = x$
Then $\rho$ is not a [[Definition:Closed Mapping|closed mapping]].
The same applies with the [[Definition:Second Projection|second projection]] on $\R^2$.

Citation: {"source": "ProofWiki, \"Projection on Real Euclidean Plane is not Closed Mapping\"", "url": "https://proofwiki.org/wiki/Projection_on_Real_Euclidean_Plane_is_not_Closed_Mapping", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11008_d55d546500 : ¬ IsClosedMap (fun p : ℝ × ℝ => p.1) ∧ ¬ IsClosedMap (fun p : ℝ × ℝ => p.2) := by
  have hfirst : ¬ IsClosedMap (fun p : ℝ × ℝ => p.1) := by
    intro h
    let S : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}
    have hS : IsClosed S := by
      dsimp [S]
      exact isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
    have himage : IsClosed ((fun p : ℝ × ℝ => p.1) '' S) := h S hS
    have hzero : (0 : ℝ) ∈ (fun p : ℝ × ℝ => p.1) '' S := by
      apply himage.mem_of_tendsto (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) (b := Filter.atTop)
      · exact tendsto_one_div_add_atTop_nhds_zero_nat
      · filter_upwards with n
        refine ⟨(1 / ((n : ℝ) + 1), (n : ℝ) + 1), ?_, ?_⟩
        · dsimp [S]
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp
        · rfl
    rcases hzero with ⟨p, hp, hfp⟩
    dsimp [S] at hp
    change p.1 = 0 at hfp
    simp [hfp] at hp
  constructor
  · exact hfirst
  · intro hsecond
    have hc : IsClosedMap ((fun p : ℝ × ℝ => p.2) ∘ Prod.swap) :=
      hsecond.comp (isClosedMap_swap : IsClosedMap (Prod.swap : ℝ × ℝ → ℝ × ℝ))
    have heq : (fun p : ℝ × ℝ => p.2) ∘ Prod.swap = (fun p => p.1) := by
      funext p
      rfl
    rw [heq] at hc
    exact hfirst hc
