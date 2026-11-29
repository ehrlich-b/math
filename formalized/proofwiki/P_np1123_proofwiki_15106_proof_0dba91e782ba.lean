module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence of Lindelöf Space which is not Sigma-Compact\"", "url": "https://proofwiki.org/wiki/Existence_of_Lindelöf_Space_which_is_not_Sigma-Compact"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-0xd9dtkn.lean"], "exit": 0}, "proof_sha256": "0dba91e782baa1d9eef65f720b9596b3416b66fbe2da85a7b02a5b2bb741784f", "stored_at": "2026-11-24T16:01:11+00:00"}
-/

public section

/--
There exists at least one example of a [[Definition:Sigma-Compact Space|$\sigma$-compact topological space]] which is not also a [[Definition:Compact Topological Space|compact space]].

Citation: {"source": "ProofWiki, \"Existence of Lindelöf Space which is not Sigma-Compact\"", "url": "https://proofwiki.org/wiki/Existence_of_Lindelöf_Space_which_is_not_Sigma-Compact", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15106_95d7187df2 : ∃ (α : Type) (t : TopologicalSpace α), Nonempty (@SigmaCompactSpace α t) ∧ ¬ Nonempty (@CompactSpace α t) := by
  refine ⟨ℕ, ⊥, ?_, ?_⟩
  · exact ⟨SigmaCompactSpace_iff_exists_compact_covering.mpr
      ⟨fun n => {n}, fun _ => isCompact_singleton, by ext x; simp⟩⟩
  · rintro ⟨h⟩
    exact Finite.false (@finite_of_compact_of_discrete ℕ ⊥ h (discreteTopology_bot ℕ))
