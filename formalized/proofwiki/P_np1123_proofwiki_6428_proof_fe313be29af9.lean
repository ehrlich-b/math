module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Reflexive Closure of Antisymmetric Relation is Antisymmetric\"", "url": "https://proofwiki.org/wiki/Reflexive_Closure_of_Antisymmetric_Relation_is_Antisymmetric"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-50p3fwa3.lean"], "exit": 0}, "proof_sha256": "fe313be29af96f773d6bda270e08bdc49cded07b5aa1b1c648b56df0b3e4a5ca", "stored_at": "2026-11-24T16:01:06+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\mathcal R$ be an [[Definition:Antisymmetric Relation|antisymmetric relation]] on $S$.
Let $\mathcal R^=$ be the [[Definition:Reflexive Closure|reflexive closure]] of $\mathcal R$.
Then $\mathcal R^=$ is also [[Definition:Antisymmetric Relation|antisymmetric]].

Citation: {"source": "ProofWiki, \"Reflexive Closure of Antisymmetric Relation is Antisymmetric\"", "url": "https://proofwiki.org/wiki/Reflexive_Closure_of_Antisymmetric_Relation_is_Antisymmetric", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6428_c7de3a4d04 : ∀ {α : Type*} (S : Set α) (R : α → α → Prop),
  (∀ x y, x ∈ S → y ∈ S → R x y → R y x → x = y) →
  ∀ x y, x ∈ S → y ∈ S → (R x y ∨ x = y) → (R y x ∨ y = x) → x = y := by
  intro α S R h x y hx hy hxy hyx
  rcases hxy with hR | rfl
  · rcases hyx with hR' | hEq'
    · exact h x y hx hy hR hR'
    · exact hEq'.symm
  · rfl
