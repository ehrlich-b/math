module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Image of Intersection under Relation\"", "url": "https://proofwiki.org/wiki/Image_of_Intersection_under_Relation"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7h9amb_7.lean"], "exit": 0}, "proof_sha256": "88c3d90119b7feb47f46eb61620c8fb1e5c9df7f10691c6ba2d093ff02288cd5", "stored_at": "2026-11-24T17:00:45+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]].
Let $\RR \subseteq S \times T$ be a [[Definition:Relation|relation]].
Let $S_1$ and $S_2$ be [[Definition:Subset|subsets]] of $S$.
Then:
:$\RR \sqbrk {S_1 \cap S_2} \subseteq \RR \sqbrk {S_1} \cap \RR \sqbrk {S_2}$
That is, the [[Definition:Image of Subset under Relation|image]] of the [[Definition:Set Intersection|intersection]] of [[Definition:Subset|subsets]] of $S$ is a [[Definition:Subset|subset]] of the [[Definition:Set Intersection|intersection]] of their [[Definition:Image of Subset under Relation|images]].

Citation: {"source": "ProofWiki, \"Image of Intersection under Relation\"", "url": "https://proofwiki.org/wiki/Image_of_Intersection_under_Relation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_168_81cd2dea29 : ∀ {S T : Type*} (R : Set (S × T)) (S₁ S₂ : Set S),
  {t : T | ∃ s ∈ S₁ ∩ S₂, (s, t) ∈ R} ⊆
    {t : T | ∃ s ∈ S₁, (s, t) ∈ R} ∩ {t : T | ∃ s ∈ S₂, (s, t) ∈ R} := by
  intro S T R S₁ S₂ t
  rintro ⟨s, hs, hR⟩
  exact ⟨⟨s, hs.1, hR⟩, ⟨s, hs.2, hR⟩⟩
