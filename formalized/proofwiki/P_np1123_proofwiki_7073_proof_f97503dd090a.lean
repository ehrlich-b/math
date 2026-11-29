module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Principle of Composition/Formulation 1/Forward Implication\"", "url": "https://proofwiki.org/wiki/Principle_of_Composition/Formulation_1/Forward_Implication"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3wohklq9.lean"], "exit": 0}, "proof_sha256": "f97503dd090a8e2d344f4a0057a0bea64e51eaa2401ad03605f2eb0d864f71b1", "stored_at": "2026-11-24T14:00:33+00:00"}
-/

public section

/--
:$\paren {p \implies r} \lor \paren {q \implies r} \vdash \paren {p \land q} \implies r$

Citation: {"source": "ProofWiki, \"Principle of Composition/Formulation 1/Forward Implication\"", "url": "https://proofwiki.org/wiki/Principle_of_Composition/Formulation_1/Forward_Implication", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7073_9616a72f9b : ∀ {p q r : Prop}, ((p → r) ∨ (q → r)) → ((p ∧ q) → r) := by
  rintro p q r (hpr | hqr) ⟨hp, hq⟩ <;> tauto
