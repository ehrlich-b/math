module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rule of Distribution/Conjunction Distributes over Disjunction/Left Distributive/Formulation 2\"", "url": "https://proofwiki.org/wiki/Rule_of_Distribution/Conjunction_Distributes_over_Disjunction/Left_Distributive/Formulation_2"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ip53eyfj.lean"], "exit": 0}, "proof_sha256": "c8faf63aca7bf69532e6f28064a052b2dd83debfe3d55b5edc685c25c91d8eab", "stored_at": "2026-11-24T16:01:07+00:00"}
-/

public section

/--
:$\vdash \paren {p \land \paren {q \lor r} } \iff \paren {\paren {p \land q} \lor \paren {p \land r} }$

Citation: {"source": "ProofWiki, \"Rule of Distribution/Conjunction Distributes over Disjunction/Left Distributive/Formulation 2\"", "url": "https://proofwiki.org/wiki/Rule_of_Distribution/Conjunction_Distributes_over_Disjunction/Left_Distributive/Formulation_2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6701_4120e1c745 : ∀ (p q r : Prop), (p ∧ (q ∨ r)) ↔ ((p ∧ q) ∨ (p ∧ r)) := by
  intro p q r
  constructor
  · rintro ⟨hp, hq | hr⟩
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr ⟨hp, hr⟩
  · rintro (⟨hp, hq⟩ | ⟨hp, hr⟩)
    · exact ⟨hp, Or.inl hq⟩
    · exact ⟨hp, Or.inr hr⟩
