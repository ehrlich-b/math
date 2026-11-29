module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Upper Closure of Coarser Subset is Subset of Upper Closure\"", "url": "https://proofwiki.org/wiki/Upper_Closure_of_Coarser_Subset_is_Subset_of_Upper_Closure"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ohg90cnx.lean"], "exit": 0}, "proof_sha256": "37d1bef75978b4b4a02638a02ac37d4f2c8aacba7cdd1cbb365a9b4d7717a701", "stored_at": "2026-11-24T12:00:39+00:00"}
-/

public section

/--
Let $L = \left({S, \preceq}\right)$ be a [[Definition:Preordered Set|preordered set]].
Let $A, B$ be [[Definition:Subset|subsets]] of $S$ such that
:$A$ is [[Definition:Coarser Subset (Order Theory)|coarser]] than $B$.
Then $A^\succeq \subseteq B^\succeq$

Citation: {"source": "ProofWiki, \"Upper Closure of Coarser Subset is Subset of Upper Closure\"", "url": "https://proofwiki.org/wiki/Upper_Closure_of_Coarser_Subset_is_Subset_of_Upper_Closure", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13572_5ce941d509 : ∀ {S : Type*} [Preorder S] (A B : Set S), (∀ a ∈ A, ∃ b ∈ B, b ≤ a) → {x | ∃ a ∈ A, a ≤ x} ⊆ {x | ∃ b ∈ B, b ≤ x} := by
  rintro S _ A B h x ⟨a, ha, hax⟩
  obtain ⟨b, hb, hba⟩ := h a ha
  exact ⟨b, hb, hba.trans hax⟩
