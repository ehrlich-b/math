module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Duality Principle (Category Theory)/Conceptual Duality\"", "url": "https://proofwiki.org/wiki/Duality_Principle_(Category_Theory)/Conceptual_Duality"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-0t7txhcu.lean"], "exit": 0}, "proof_sha256": "c4fb91fc69680f10bc28937e7beae8aebd850fdda7a802e3d09d8c85bc40e9a1", "stored_at": "2026-11-24T14:00:38+00:00"}
-/

public section

/--
Let $\Sigma$ be a [[Definition:Statement|statement]] about [[Definition:Metacategory|metacategories]], be it in [[Definition:Natural Language|natural language]] or otherwise.
Suppose that $\Sigma$ holds for all [[Definition:Metacategory|metacategories]].
Then so does its [[Definition:Dual Statement (Category Theory)|dual statement]] $\Sigma^*$.

Citation: {"source": "ProofWiki, \"Duality Principle (Category Theory)/Conceptual Duality\"", "url": "https://proofwiki.org/wiki/Duality_Principle_(Category_Theory)/Conceptual_Duality", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5771_f4d4bd18fa : ∀ (P : ∀ (C : Type) [CategoryTheory.Category C], Prop), (∀ (C : Type) [CategoryTheory.Category C], P C) → ∀ (C : Type) [CategoryTheory.Category C], P Cᵒᵖ := by
  intro P h C
  exact h Cᵒᵖ
