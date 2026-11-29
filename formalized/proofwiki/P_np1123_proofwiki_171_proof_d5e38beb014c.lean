module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Preimage of Intersection under Relation\"", "url": "https://proofwiki.org/wiki/Preimage_of_Intersection_under_Relation"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4pqhfzln.lean"], "exit": 0}, "proof_sha256": "d5e38beb014c7c8ba160ed155f829caeeb2b054dd11a6b1522e9a4595ee60f45", "stored_at": "2026-11-24T12:00:42+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]].
Let $\mathcal R \subseteq S \times T$ be a [[Definition:Relation|relation]].
Let $C$ and $D$ be [[Definition:Subset|subsets]] of $T$.
Then:
:$\mathcal R^{-1} \left[{C \cap D}\right] \subseteq \mathcal R^{-1} \left[{C}\right] \cap \mathcal R^{-1} \left[{D}\right]$

Citation: {"source": "ProofWiki, \"Preimage of Intersection under Relation\"", "url": "https://proofwiki.org/wiki/Preimage_of_Intersection_under_Relation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_171_2b43404067 : ∀ {α β : Type*} (S : Set α) (T : Set β) (R : Set (α × β)), R ⊆ S ×ˢ T → ∀ (C D : Set β), C ⊆ T → D ⊆ T → {x : α | ∃ y : β, (x, y) ∈ R ∧ y ∈ C ∩ D} ⊆ ({x : α | ∃ y : β, (x, y) ∈ R ∧ y ∈ C} ∩ {x : α | ∃ y : β, (x, y) ∈ R ∧ y ∈ D}) := by
  intro α β S T R hR C D hC hD x hx
  rcases hx with ⟨y, hxy, hy⟩
  rcases hy with ⟨hyC, hyD⟩
  exact ⟨⟨y, hxy, hyC⟩, ⟨y, hxy, hyD⟩⟩
