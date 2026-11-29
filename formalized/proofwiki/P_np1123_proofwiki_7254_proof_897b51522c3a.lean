module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Factor Principles/Conjunction on Right/Formulation 1/Proof 1\"", "url": "https://proofwiki.org/wiki/Factor_Principles/Conjunction_on_Right/Formulation_1/Proof_1"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-hrkx_auy.lean"], "exit": 0}, "proof_sha256": "897b51522c3a251ff934e9d57a1dc88933ddd17f28b058c81980bc9bd4dd84cc", "stored_at": "2026-11-24T12:00:44+00:00"}
-/

public section

/--
: $p \implies q \vdash \left({p \land r}\right) \implies \left ({q \land r}\right)$

Citation: {"source": "ProofWiki, \"Factor Principles/Conjunction on Right/Formulation 1/Proof 1\"", "url": "https://proofwiki.org/wiki/Factor_Principles/Conjunction_on_Right/Formulation_1/Proof_1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7254_ec8c6046a7 : ∀ (p q r : Prop), (p → q) → (p ∧ r → q ∧ r) := by
  intro p q r hp ⟨h, hr⟩
  exact ⟨hp h, hr⟩
