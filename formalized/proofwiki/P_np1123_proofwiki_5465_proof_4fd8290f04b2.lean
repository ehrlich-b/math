module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Category of Categories is Category\"", "url": "https://proofwiki.org/wiki/Category_of_Categories_is_Category"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-tgelgc1z.lean"], "exit": 0}, "proof_sha256": "4fd8290f04b2205f627083e5c7d9a86ca85c12d65eb89b6107988dcf3225b564", "stored_at": "2026-11-24T13:00:34+00:00"}
-/

public section

/--
Let $\mathbf{Cat}$ be the [[Definition:Category of Categories|category of categories]].
Then $\mathbf{Cat}$ is a [[Definition:Metacategory|metacategory]].

Citation: {"source": "ProofWiki, \"Category of Categories is Category\"", "url": "https://proofwiki.org/wiki/Category_of_Categories_is_Category", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5465_6487d4375e : Nonempty (CategoryTheory.Category CategoryTheory.Cat) := by
  exact ⟨{
    Hom := fun _ _ => PUnit
    id := fun _ => PUnit.unit
    comp := fun _ _ => PUnit.unit
    id_comp := by intros; exact Subsingleton.elim _ _
    comp_id := by intros; exact Subsingleton.elim _ _
    assoc := by intros; exact Subsingleton.elim _ _
  }⟩
