module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Double Negation Elimination implies Law of Excluded Middle/Proof 2\"", "url": "https://proofwiki.org/wiki/Double_Negation_Elimination_implies_Law_of_Excluded_Middle/Proof_2"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-jecnu2y0.lean"], "exit": 0}, "proof_sha256": "0c3ff532fabfb19dfec0b8dbba44cecddb56676e29a7dc650ab6d27f60a20ff3", "stored_at": "2026-11-24T15:01:11+00:00"}
-/

public section

/--
Let the [[Double Negation Elimination|Law of Double Negation Elimination]] be supposed to hold:
:$\neg \neg p \vdash p$
Then the [[Law of Excluded Middle]] likewise holds:
:$\vdash p \lor \neg p$

Citation: {"source": "ProofWiki, \"Double Negation Elimination implies Law of Excluded Middle/Proof 2\"", "url": "https://proofwiki.org/wiki/Double_Negation_Elimination_implies_Law_of_Excluded_Middle/Proof_2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7685_aca9fd263e : (∀ p : Prop, ¬¬p → p) → ∀ p : Prop, p ∨ ¬p := by
  intro dne p
  exact dne _ (fun h => h (Or.inr (fun hp => h (Or.inl hp))))
