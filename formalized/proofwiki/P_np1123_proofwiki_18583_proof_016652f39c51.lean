module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Union of Class is Subset implies Class is Transitive\"", "url": "https://proofwiki.org/wiki/Union_of_Class_is_Subset_implies_Class_is_Transitive"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-15hi2c6v.lean"], "exit": 0}, "proof_sha256": "016652f39c51e4afb846598036f5a7c7bd1b2c3de1be6e1e9d9221b5fc4eae43", "stored_at": "2026-11-24T16:01:03+00:00"}
-/

public section

/--
Let $A$ be a [[Definition:Class (Class Theory)|class]].
Let $\displaystyle \bigcup A$ denote the [[Definition:Union of Class|union]] of $A$.
Let:
:$\displaystyle \bigcup A \subseteq A$
Then $A$ is [[Definition:Transitive Class|transitive]].

Citation: {"source": "ProofWiki, \"Union of Class is Subset implies Class is Transitive\"", "url": "https://proofwiki.org/wiki/Union_of_Class_is_Subset_implies_Class_is_Transitive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18583_33624e350c : ∀ (α : Type*) (mem : α → α → Prop) (A : Set α), ({x : α | ∃ y ∈ A, mem x y} : Set α) ⊆ A → ∀ y ∈ A, ∀ x, mem x y → x ∈ A := by
  intro α mem A h y hy x hxy; exact h ⟨y, hy, hxy⟩
