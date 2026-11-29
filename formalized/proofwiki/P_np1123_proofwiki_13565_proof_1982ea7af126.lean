module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Coarser Between Generator Set and Filter is Generator Set of Filter\"", "url": "https://proofwiki.org/wiki/Coarser_Between_Generator_Set_and_Filter_is_Generator_Set_of_Filter"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-j3tr3wwa.lean"], "exit": 0}, "proof_sha256": "1982ea7af126db3085d70fb331d5f817b03ee2bd41b09b482772dc595ee900c5", "stored_at": "2026-11-24T13:00:31+00:00"}
-/

public section

/--
Let $L = \left({S, \wedge, \preceq}\right)$ be a [[Definition:Meet Semilattice|meet semilattice]].
Let $F$ be a [[Definition:Filter|filter]] on $L$.
Let $G$ be a [[Definition:Generator Set of Filter|generator set]] of $F$.
Let $A$ be a [[Definition:Subset|subset]] of $S$ such that
:$G$ is [[Definition:Coarser Subset (Order Theory)|coarser]] than $A$ and $A$ is [[Definition:Coarser Subset (Order Theory)|coarser]] than $F$.
Then $A$ is [[Definition:Generator Set of Filter|generator set]] of $F$.

Citation: {"source": "ProofWiki, \"Coarser Between Generator Set and Filter is Generator Set of Filter\"", "url": "https://proofwiki.org/wiki/Coarser_Between_Generator_Set_and_Filter_is_Generator_Set_of_Filter", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13565_fdc476a270 : ∀ {S : Type*} [SemilatticeInf S] (F G A : Set S),
  (F.Nonempty ∧
    (∀ ⦃x y : S⦄, x ∈ F → x ≤ y → y ∈ F) ∧
    (∀ ⦃x y : S⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F)) →
  (G ⊆ F ∧ ∀ ⦃x : S⦄, x ∈ F → ∃ g, g ∈ G ∧ g ≤ x) →
  (∀ ⦃g : S⦄, g ∈ G → ∃ a, a ∈ A ∧ a ≤ g) →
  (∀ ⦃a : S⦄, a ∈ A → ∃ f, f ∈ F ∧ f ≤ a) →
  (A ⊆ F ∧ ∀ ⦃x : S⦄, x ∈ F → ∃ a, a ∈ A ∧ a ≤ x) := by
  intro S inst F G A hF hGF hGA hAF
  constructor
  · intro a ha
    obtain ⟨f, hf, hfa⟩ := hAF ha
    exact hF.2.1 hf hfa
  · intro x hx
    obtain ⟨g, hg, hgx⟩ := hGF.2 hx
    obtain ⟨a, ha, hag⟩ := hGA hg
    exact ⟨a, ha, le_trans hag hgx⟩
