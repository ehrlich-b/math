module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power Set is Closed under Union\"", "url": "https://proofwiki.org/wiki/Power_Set_is_Closed_under_Union"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5tvyvon7.lean"], "exit": 0}, "proof_sha256": "1e6e02007105303b2b60ce1dce9261e2897cc3e3d4a7f136fae21a00bab48cf5", "stored_at": "2026-11-24T13:00:39+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\powerset S$ be the [[Definition:Power Set|power set]] of $S$.
Then:
:$\forall A, B \in \powerset S: A \cup B \in \powerset S$

Citation: {"source": "ProofWiki, \"Power Set is Closed under Union\"", "url": "https://proofwiki.org/wiki/Power_Set_is_Closed_under_Union", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1976_45bab48ce7 : ∀ {α : Type*} (S A B : Set α), A ∈ Set.powerset S → B ∈ Set.powerset S → A ∪ B ∈ Set.powerset S := by
  intro α S A B hA hB
  rw [Set.mem_powerset_iff] at hA hB ⊢
  exact Set.union_subset hA hB
