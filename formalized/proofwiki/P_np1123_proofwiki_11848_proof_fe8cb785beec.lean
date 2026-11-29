module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Singleton is Directed and Filtered Subset\"", "url": "https://proofwiki.org/wiki/Singleton_is_Directed_and_Filtered_Subset"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-i1ata_cp.lean"], "exit": 0}, "proof_sha256": "fe8cb785beeca0c7cdc137581bc887c2b884966ae39eb56ad0f026bc2e348f54", "stored_at": "2026-11-24T16:01:01+00:00"}
-/

public section

/--
Let $\struct {S, \precsim}$ be a [[Definition:Preordered Set|preordered set]].
Let $x$ be an [[Definition:Element|element]] of $S$.
Then $\set x$ is [[Definition:Directed Subset|directed]] and [[Definition:Filtered Subset|filtered subset]] of $S$.

Citation: {"source": "ProofWiki, \"Singleton is Directed and Filtered Subset\"", "url": "https://proofwiki.org/wiki/Singleton_is_Directed_and_Filtered_Subset", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11848_83540ae23a : ∀ {S : Type*} [Preorder S] (x : S),
  DirectedOn (· ≤ ·) ({x} : Set S) ∧ DirectedOn (fun a b => b ≤ a) ({x} : Set S) := by
  intro S _ x
  constructor <;> intro a ha b hb <;>
    simp only [Set.mem_singleton_iff] at ha hb <;> subst a <;> subst b <;>
    exact ⟨x, by simp, le_rfl, le_rfl⟩
