module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Real Function is Continuous at Isolated Point\"", "url": "https://proofwiki.org/wiki/Real_Function_is_Continuous_at_Isolated_Point"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-isuaaz5h.lean"], "exit": 0}, "proof_sha256": "4d5b6e109887b2dc8060180526764174bac4d542407d28292fa1fcecca392716", "stored_at": "2026-11-24T13:00:28+00:00"}
-/

public section

/--
Let $A \subseteq \R$ be any [[Definition:Subset|subset]] of the [[Definition:Real Number|real numbers]].
Let $f: A \to \R$ be a [[Definition:Real Function|real function]].
Let $x \in A$ be an [[Definition:Isolated Point (Real Analysis)|isolated point]] of $A$.
Then $f$ is [[Definition:Continuous Real Function at Point|continuous]] at $x$.

Citation: {"source": "ProofWiki, \"Real Function is Continuous at Isolated Point\"", "url": "https://proofwiki.org/wiki/Real_Function_is_Continuous_at_Isolated_Point", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5865_e666bf4d7f : ∀ (A : Set ℝ) (f : A → ℝ) (x : A), (∃ ε : ℝ, 0 < ε ∧ ∀ y : A, dist (y : ℝ) (x : ℝ) < ε → y = x) → ContinuousAt f x := by
  intro A f x h
  rcases h with ⟨ε, hε, hiso⟩
  change ∀ s ∈ nhds (f x), {y : A | f y ∈ s} ∈ nhds x
  intro s hs
  have hx : f x ∈ s := mem_of_mem_nhds hs
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x hε)
  intro y hy
  have hyx := hiso y (by simpa only [Subtype.dist_eq] using (show dist y x < ε from hy))
  simpa [hyx] using hx
