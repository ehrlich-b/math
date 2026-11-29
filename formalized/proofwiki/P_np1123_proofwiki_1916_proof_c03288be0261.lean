module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power Set is Algebra of Sets\"", "url": "https://proofwiki.org/wiki/Power_Set_is_Algebra_of_Sets"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-gw1e29h5.lean"], "exit": 0}, "proof_sha256": "c03288be02613b31218198c8478b1889bdcbc151dbc69e6d1c67a569e63f2b6a", "stored_at": "2026-11-24T16:00:53+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\mathcal P \left({S}\right)$ be the [[Definition:Power Set|power set]] of $S$.
Then $\mathcal P \left({S}\right)$ is an [[Definition:Algebra of Sets|algebra of sets]] where $S$ is the [[Definition:Unit of System of Sets|unit]].

Citation: {"source": "ProofWiki, \"Power Set is Algebra of Sets\"", "url": "https://proofwiki.org/wiki/Power_Set_is_Algebra_of_Sets", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1916_9236119eb3 : ∀ {α : Type*} (S : Set α),
    S ∈ Set.powerset S ∧
      (∀ A ∈ Set.powerset S, S \ A ∈ Set.powerset S) ∧
      (∀ A B, A ∈ Set.powerset S → B ∈ Set.powerset S → A ∪ B ∈ Set.powerset S) := by
  intro α S
  refine ⟨Set.Subset.rfl, ?_, ?_⟩
  · intro A _
    change S \ A ⊆ S
    exact Set.sdiff_subset
  · intro A B hA hB
    change A ∪ B ⊆ S
    change A ⊆ S at hA
    change B ⊆ S at hB
    exact Set.union_subset hA hB
