module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Isomorphism (Category Theory) is Epic\"", "url": "https://proofwiki.org/wiki/Isomorphism_(Category_Theory)_is_Epic"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9jhf3azk.lean"], "exit": 0}, "proof_sha256": "d137ef39f3740741b4b6a8848be3adc2f3d2cdc30ebdf44528ba1758d37352d5", "stored_at": "2026-11-24T14:00:26+00:00"}
-/

public section

/--
Let $\mathbf C$ be a [[Definition:Metacategory|metacategory]].
Let $f: C \to D$ be an [[Definition:Isomorphism (Category Theory)|isomorphism]].
Then $f: C \twoheadrightarrow D$ is [[Definition:Epimorphism (Category Theory)|epic]].

Citation: {"source": "ProofWiki, \"Isomorphism (Category Theory) is Epic\"", "url": "https://proofwiki.org/wiki/Isomorphism_(Category_Theory)_is_Epic", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5558_7e1a370467 : ∀ {C : Type u} [CategoryTheory.Category C] {X Y : C} (f : X ⟶ Y), CategoryTheory.IsIso f → CategoryTheory.Epi f := by
  intro C _ X Y f hf
  infer_instance
