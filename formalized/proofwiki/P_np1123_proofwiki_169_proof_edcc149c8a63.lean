module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Image of Set Difference under Relation\"", "url": "https://proofwiki.org/wiki/Image_of_Set_Difference_under_Relation"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-yvvu_8o0.lean"], "exit": 0}, "proof_sha256": "edcc149c8a63c7b3914e3597a03a4fa6f8a3a06397e0a2c45ecbf351778d0e8d", "stored_at": "2026-11-24T14:00:31+00:00"}
-/

public section

/--
Let $\RR \subseteq S \times T$ be a [[Definition:Relation|relation]].
Let $A$ and $B$ be [[Definition:Subset|subsets]] of $S$.
Then:
:$\RR \sqbrk A \setminus \RR \sqbrk B \subseteq \RR \sqbrk {A \setminus B}$
where:
:$\setminus$ denotes [[Definition:Set Difference|set difference]]
:$\RR \sqbrk A$ denotes [[Definition:Image of Subset under Relation|image of $A$ under $\RR$]].

Citation: {"source": "ProofWiki, \"Image of Set Difference under Relation\"", "url": "https://proofwiki.org/wiki/Image_of_Set_Difference_under_Relation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_169_52eb5b059a : {S T : Type} → (R : Set (S × T)) → (A B : Set S) →
  ({t : T | ∃ s, s ∈ A ∧ (s, t) ∈ R} \ {t : T | ∃ s, s ∈ B ∧ (s, t) ∈ R}) ⊆
    {t : T | ∃ s, s ∈ A \ B ∧ (s, t) ∈ R} := by
  intro S T R A B t ht
  rcases ht with ⟨⟨s, hsA, hsR⟩, htB⟩
  exact ⟨s, ⟨hsA, fun hsB => htB ⟨s, hsB, hsR⟩⟩, hsR⟩
