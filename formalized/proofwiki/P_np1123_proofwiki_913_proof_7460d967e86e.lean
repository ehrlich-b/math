module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Alternating Group is Normal Subgroup of Symmetric Group\"", "url": "https://proofwiki.org/wiki/Alternating_Group_is_Normal_Subgroup_of_Symmetric_Group"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-cc95_ct_.lean"], "exit": 0}, "proof_sha256": "7460d967e86e45b0c3537a329a2be9088de3b5d9b2b3cd3acc9e63565195b07a", "stored_at": "2026-11-24T14:00:34+00:00"}
-/

public section

/--
Let $n \ge 2$ be a [[Definition:Natural Number|natural number]].
Let $S_n$ denote the [[Definition:Symmetric Group on n Letters|symmetric group on $n$ letters]].
Let $A_n$ be the [[Definition:Alternating Group|alternating group on $n$ letters]].
Then $A_n$ is a [[Definition:Normal Subgroup|normal subgroup]] of $S_n$ whose [[Definition:Index of Subgroup|index]] is $2$.

Citation: {"source": "ProofWiki, \"Alternating Group is Normal Subgroup of Symmetric Group\"", "url": "https://proofwiki.org/wiki/Alternating_Group_is_Normal_Subgroup_of_Symmetric_Group", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_913_353e6c8c99 : ∀ n : ℕ, 2 ≤ n → (alternatingGroup (Fin n)).Normal ∧ (alternatingGroup (Fin n)).index = 2 := by
  intro n hn
  have hntriv : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact ⟨inferInstance, @alternatingGroup.index_eq_two (Fin n) inferInstance inferInstance hntriv⟩
