module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Principle of Commutation/Reverse Implication/Formulation 1/Proof\"", "url": "https://proofwiki.org/wiki/Principle_of_Commutation/Reverse_Implication/Formulation_1/Proof"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-jqmzms_f.lean"], "exit": 0}, "proof_sha256": "be320a313fc1246b1177f8150e2e694dacb47b0352dc9b7275599eee2ceca479", "stored_at": "2026-11-24T14:00:27+00:00"}
-/

public section

/--
: $q \implies \left({p \implies r}\right) \vdash p \implies \left({q \implies r}\right)$

Citation: {"source": "ProofWiki, \"Principle of Commutation/Reverse Implication/Formulation 1/Proof\"", "url": "https://proofwiki.org/wiki/Principle_of_Commutation/Reverse_Implication/Formulation_1/Proof", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6991_080d6885ba : ∀ (p q r : Prop), (q → (p → r)) → p → (q → r) := by
  intros p q r h hp hq
  exact h hq hp
