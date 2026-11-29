module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Distance from Subset to Supremum\"", "url": "https://proofwiki.org/wiki/Distance_from_Subset_to_Supremum"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-leu7zeu3.lean"], "exit": 0}, "proof_sha256": "a733ec8a154c3329164601a85c2347fe9a6bebdb76770059b42c3772f6191720", "stored_at": "2026-11-24T15:01:12+00:00"}
-/

public section

/--
Let $S \subseteq \R$ be a [[Definition:Subset|subset]] of the [[Definition:Real Numbers|real numbers]].
Suppose that the [[Definition:Supremum of Subset of Real Numbers|supremum]] $\sup S$ of $S$ exists.
Then:
:$\map d {\sup S, S} = 0$
where $\map d {\sup S, S}$ is the [[Definition:Distance between Element and Subset of Real Numbers|distance between $\sup S$ and $S$]].

Citation: {"source": "ProofWiki, \"Distance from Subset to Supremum\"", "url": "https://proofwiki.org/wiki/Distance_from_Subset_to_Supremum", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9295_eed9914902 : ∀ S : Set ℝ, ∀ x : ℝ, IsLUB S x → Metric.infDist x S = 0 := by
  intro S x h
  have hx : x ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_contra hn
    have hub : x - ε ∈ upperBounds S := by
      intro y hy
      have hyx : y ≤ x := h.1 hy
      by_contra hnot
      have hylt : x - ε < y := lt_of_not_ge hnot
      apply hn
      refine ⟨y, hy, ?_⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
      linarith
    linarith [h.2 hub]
  exact Metric.infDist_zero_of_mem_closure hx
