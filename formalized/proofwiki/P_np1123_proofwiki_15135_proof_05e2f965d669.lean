module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Infinite Product of Weakly Locally Compact Spaces is not always Weakly Locally Compact\"", "url": "https://proofwiki.org/wiki/Infinite_Product_of_Weakly_Locally_Compact_Spaces_is_not_always_Weakly_Locally_Compact"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-vxsoym01.lean"], "exit": 0}, "proof_sha256": "05e2f965d669401eafb381bbe961e45332cb7608d70b0080d771c46670ed1b68", "stored_at": "2026-11-24T16:01:02+00:00"}
-/

public section

/--
Let $I$ be an [[Definition:Indexing Set|indexing set]] with [[Definition:Infinite Set|infinite cardinality]].
Let $\family {\struct {S_\alpha, \tau_\alpha} }_{\alpha \mathop \in I}$ be a [[Definition:Indexed Family|family]] of [[Definition:Topological Space|topological spaces]] [[Definition:Indexed Family|indexed]] by $I$.
Let $\displaystyle \struct {S, \tau} = \prod_{\alpha \mathop \in I} \struct {S_\alpha, \tau_\alpha}$ be the [[Definition:Product Space of Topological Spaces|product space]] of $\family {\struct {S_\alpha, \tau_\alpha} }_{\alpha \mathop \in I}$.
Let each of $\struct {S_\alpha, \tau_\alpha}$ be [[Definition:Weakly Locally Compact Space|weakly locally compact-compact]].
Then it is not necessarily the case that $\struct {S, \tau}$ is also [[Definition:Weakly Locally Compact Space|weakly locally compact]].

Citation: {"source": "ProofWiki, \"Infinite Product of Weakly Locally Compact Spaces is not always Weakly Locally Compact\"", "url": "https://proofwiki.org/wiki/Infinite_Product_of_Weakly_Locally_Compact_Spaces_is_not_always_Weakly_Locally_Compact", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15135_81504de9b6 : ∃ (I : Type) (_ : Infinite I) (X : I → TopCat), (∀ i, WeaklyLocallyCompactSpace (X i)) ∧ ¬ WeaklyLocallyCompactSpace (∀ i, X i) := by
  refine ⟨ℕ, inferInstance, fun _ => TopCat.of (ULift ℝ), ?_, ?_⟩
  · intro i
    exact Homeomorph.ulift.isClosedEmbedding.weaklyLocallyCompactSpace
  · intro h
    obtain ⟨K, hK, hN⟩ := h.exists_compact_mem_nhds (fun _ : ℕ => (0 : ULift ℝ))
    rw [nhds_pi, Filter.mem_pi] at hN
    obtain ⟨s, hs, U, hU, hsub⟩ := hN
    obtain ⟨j, hj⟩ := hs.exists_notMem
    have hc : IsCompact ((fun f : ℕ → ULift ℝ => (f j).down) '' K) :=
      hK.image (Homeomorph.ulift.continuous_toFun.comp (continuous_apply j))
    have hsurj : (Set.univ : Set ℝ) ⊆ (fun f : ℕ → ULift ℝ => (f j).down) '' K := by
      intro r _
      let f : ℕ → ULift ℝ := fun i => if i = j then ULift.up r else 0
      have hf : f ∈ Set.pi s U := by
        intro i hi
        have hij : i ≠ j := fun he => hj (he ▸ hi)
        have h0 : (0 : ULift ℝ) ∈ U i := mem_of_mem_nhds (hU i)
        simpa [f, hij] using h0
      refine ⟨f, hsub hf, ?_⟩
      simp [f]
    have hu : IsCompact (Set.univ : Set ℝ) :=
      hc.of_isClosed_subset isClosed_univ hsurj
    exact (noncompact_univ ℝ) hu
