module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rule of Transposition/Formulation 2/Proof 2\"", "url": "https://proofwiki.org/wiki/Rule_of_Transposition/Formulation_2/Proof_2"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-82gz686h.lean"], "exit": 0}, "proof_sha256": "980a6cfd8aedf137a91e5100742b25327ca998e11a6bd388e0236ab4ec6db42c", "stored_at": "2026-11-24T15:01:10+00:00"}
-/

public section

/--
: $\vdash \left({p \implies q}\right) \iff \left({\neg q \implies \neg p}\right)$

Citation: {"source": "ProofWiki, \"Rule of Transposition/Formulation 2/Proof 2\"", "url": "https://proofwiki.org/wiki/Rule_of_Transposition/Formulation_2/Proof_2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7161_6b523e2650 : ∀ p q : Prop, (p → q) ↔ (¬ q → ¬ p) := by
  classical
  aesop
