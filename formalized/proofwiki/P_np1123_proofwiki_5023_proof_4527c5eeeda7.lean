module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set is Subset of Union/General Result\"", "url": "https://proofwiki.org/wiki/Set_is_Subset_of_Union/General_Result"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ke01p5bg.lean"], "exit": 0}, "proof_sha256": "4527c5eeeda70e7fe1a8d132d54683f8e680d816b94f1cf23be5aa0415cf9e85", "stored_at": "2026-11-24T16:01:14+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\mathcal P \left({S}\right)$ be the [[Definition:Power Set|power set]] of $S$.
Let $\mathbb S \subseteq \mathcal P \left({S}\right)$.
Then:
: $\forall T \in \mathbb S: T \subseteq \bigcup \mathbb S$

Citation: {"source": "ProofWiki, \"Set is Subset of Union/General Result\"", "url": "https://proofwiki.org/wiki/Set_is_Subset_of_Union/General_Result", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5023_2b5169d0b2 : ∀ {α : Type*} (S : Set α) (𝒮 : Set (Set α)), 𝒮 ⊆ Set.powerset S → ∀ T ∈ 𝒮, T ⊆ ⋃₀ 𝒮 := by
  intro α S 𝒮 h T ht x hx
  exact Set.mem_sUnion.mpr ⟨T, ht, hx⟩
