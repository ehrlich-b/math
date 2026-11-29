module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Antireflexive and Transitive Relation is Asymmetric\"", "url": "https://proofwiki.org/wiki/Antireflexive_and_Transitive_Relation_is_Asymmetric"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3pp0fe53.lean"], "exit": 0}, "proof_sha256": "8689906cffb9d419759f034b938ceeef81668b0407ee530595b7eed38ab105f6", "stored_at": "2026-11-24T13:00:32+00:00"}
-/

public section

/--
Let $\mathcal R \subseteq S \times S$ be a [[Definition:Relation|relation]] which is not [[Definition:Null Relation|null]].
Let $\mathcal R$ be [[Definition:Antireflexive Relation|antireflexive]] and [[Definition:Transitive Relation|transitive]].
Then $\mathcal R$ is also [[Definition:Asymmetric Relation|asymmetric]].

Citation: {"source": "ProofWiki, \"Antireflexive and Transitive Relation is Asymmetric\"", "url": "https://proofwiki.org/wiki/Antireflexive_and_Transitive_Relation_is_Asymmetric", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_182_9e10db0fa1 : ∀ {S : Type*} (R : S → S → Prop), (∃ x y, R x y) → (∀ x, ¬ R x x) → (∀ x y z, R x y → R y z → R x z) → ∀ x y, R x y → ¬ R y x := by
  intro S R _ hanti htrans x y hxy hyx
  exact hanti _ (htrans _ _ _ hxy hyx)
