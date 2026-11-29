module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closure Condition for Hausdorff Space\"", "url": "https://proofwiki.org/wiki/Closure_Condition_for_Hausdorff_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ikerg6wj.lean"], "exit": 0}, "proof_sha256": "18b21ab9b71f99a901875458082d1e3dd03c8ad2d26527120f9d63f83fc3c518", "stored_at": "2026-11-24T14:00:27+00:00"}
-/

public section

/--
Let $\struct {X, \tau}$ be a [[Definition:Topological Space|topological space]].
Then $\struct {X, \tau}$ is a [[Definition:Hausdorff Space|Hausdorff space]] {{iff}}:
:For all $x, y \in X$ such that $x \ne y$, there exists an [[Definition:Open Set (Topology)|open set]] $U$ such that $x \in U$ and $y \notin U^-$, where $U^-$ is the [[Definition:Topological Closure|closure]] of $U$.

Citation: {"source": "ProofWiki, \"Closure Condition for Hausdorff Space\"", "url": "https://proofwiki.org/wiki/Closure_Condition_for_Hausdorff_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7584_c02841f0e7 : ∀ (X : Type*) [TopologicalSpace X], T2Space X ↔ ∀ x y : X, x ≠ y → ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ y ∉ closure U := by
  intro X _
  constructor
  · intro h x y hxy
    obtain ⟨u, v, hu, hv, hxu, hyv, hdis⟩ := t2_separation hxy
    refine ⟨u, hu, hxu, ?_⟩
    have hc : closure u ⊆ vᶜ :=
      hv.isClosed_compl.closure_subset_iff.mpr fun z hz => hdis.notMem_of_mem_left hz
    exact fun hycl => hc hycl hyv
  · intro h
    refine ⟨?_⟩
    intro x y hxy
    obtain ⟨u, hu, hxu, hyu⟩ := h x y hxy
    refine ⟨u, (closure u)ᶜ, hu, isClosed_closure.isOpen_compl, hxu, hyu, ?_⟩
    exact Set.disjoint_left.mpr fun z hzU hz => hz (subset_closure hzU)
