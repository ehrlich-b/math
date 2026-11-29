module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rule of Addition/Sequent Form/Formulation 2\"", "url": "https://proofwiki.org/wiki/Rule_of_Addition/Sequent_Form/Formulation_2"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-vv70eie1.lean"], "exit": 0}, "proof_sha256": "acda23169cc1954dc0ea33d9912161254fbd652bf656b748a3d878e9f8b34c9b", "stored_at": "2026-11-24T16:01:00+00:00"}
-/

public section

/--
:$(1): \quad \vdash p \implies \paren {p \lor q}$
:$(2): \quad \vdash q \implies \paren {p \lor q}$

Citation: {"source": "ProofWiki, \"Rule of Addition/Sequent Form/Formulation 2\"", "url": "https://proofwiki.org/wiki/Rule_of_Addition/Sequent_Form/Formulation_2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11426_2b409e9247 : ∀ (p q : Prop), (p → p ∨ q) ∧ (q → p ∨ q) := by
  intro p q
  exact ⟨Or.inl, Or.inr⟩
