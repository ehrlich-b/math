module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rule of Distribution/Conjunction Distributes over Disjunction/Right Distributive/Formulation 1\"", "url": "https://proofwiki.org/wiki/Rule_of_Distribution/Conjunction_Distributes_over_Disjunction/Right_Distributive/Formulation_1"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6o60f6ns.lean"], "exit": 0}, "proof_sha256": "b090680d09c0a45b50148cce3f24b8622eefedfbaa44496bb18602134ebd7cc3", "stored_at": "2026-11-24T14:00:33+00:00"}
-/

public section

/--
:$\paren {q \lor r} \land p \dashv \vdash \paren {q \land p} \lor \paren {r \land p}$

Citation: {"source": "ProofWiki, \"Rule of Distribution/Conjunction Distributes over Disjunction/Right Distributive/Formulation 1\"", "url": "https://proofwiki.org/wiki/Rule_of_Distribution/Conjunction_Distributes_over_Disjunction/Right_Distributive/Formulation_1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6704_5ebbf3ef3b : ∀ (q r p : Prop), (q ∨ r) ∧ p ↔ (q ∧ p) ∨ (r ∧ p) := by
  intros q r p
  tauto
