module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Union of Subsets is Subset/Subset of Power Set\"", "url": "https://proofwiki.org/wiki/Union_of_Subsets_is_Subset/Subset_of_Power_Set"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-gkexhudb.lean"], "exit": 0}, "proof_sha256": "9295906d527fe28128807a3f5ba40cd7ce98838991c4d2823c18d1987ba1a3a8", "stored_at": "2026-11-24T14:00:27+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]].
Let $\powerset S$ be the [[Definition:Power Set|power set]] of $S$.
Let $\mathbb S$ be a [[Definition:Subset|subset]] of $\powerset S$.
Then:
:$\displaystyle \paren {\forall X \in \mathbb S: X \subseteq T} \implies \bigcup \mathbb S \subseteq T$

Citation: {"source": "ProofWiki, \"Union of Subsets is Subset/Subset of Power Set\"", "url": "https://proofwiki.org/wiki/Union_of_Subsets_is_Subset/Subset_of_Power_Set", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7033_87243ea9a9 : ∀ {α : Type*} (S T : Set α) (𝕊 : Set (Set α)), 𝕊 ⊆ {X | X ⊆ S} → (∀ X ∈ 𝕊, X ⊆ T) → (∀ x, x ∈ ⋃₀ 𝕊 → x ∈ T) := by
  intro α S T 𝕊 hsub hall x hx
  rcases Set.mem_sUnion.mp hx with ⟨X, hX, hxX⟩
  exact hall X hX hxX
