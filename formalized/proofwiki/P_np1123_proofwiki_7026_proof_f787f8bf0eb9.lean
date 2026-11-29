module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Equivalences are Interderivable/Proof 1\"", "url": "https://proofwiki.org/wiki/Equivalences_are_Interderivable/Proof_1"}
Model: gpt-6-luna
Run ID: chunk-1124-055918-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-e2kxin_c.lean"], "exit": 0}, "proof_sha256": "f787f8bf0eb97ad9a0ef7876fb738709c3c52df61f2c7a5ccbc938e46f6acf8a", "stored_at": "2026-11-24T12:00:37+00:00"}
-/

public section

/--
If two [[Definition:Propositional Formula|propositional formulas]] are [[Definition:Interderivable|interderivable]], they are [[Definition:Biconditional|equivalent]]:
: $\left ({p \dashv \vdash q}\right) \dashv \vdash \left ({p \iff q}\right)$

Citation: {"source": "ProofWiki, \"Equivalences are Interderivable/Proof 1\"", "url": "https://proofwiki.org/wiki/Equivalences_are_Interderivable/Proof_1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7026_cbfc089eeb : ∀ p q : Prop, ((p → q) ∧ (q → p)) ↔ (p ↔ q) := by
  intro p q
  constructor
  · intro h
    exact ⟨h.1, h.2⟩
  · intro h
    exact ⟨h.mp, h.mpr⟩
