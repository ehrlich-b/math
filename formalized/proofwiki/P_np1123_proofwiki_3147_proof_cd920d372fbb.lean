module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Exportation and Self-Conditional\"", "url": "https://proofwiki.org/wiki/Exportation_and_Self-Conditional"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-garr29xe.lean"], "exit": 0}, "proof_sha256": "cd920d372fbb1f1da6bf230b733551ebbe8e4c9205ca6b5fe061e0f08f077c9c", "stored_at": "2026-11-24T15:01:05+00:00"}
-/

public section

/--
:$p \land q \implies r \dashv \vdash \paren {p \implies q} \implies \paren {p \implies r}$

Citation: {"source": "ProofWiki, \"Exportation and Self-Conditional\"", "url": "https://proofwiki.org/wiki/Exportation_and_Self-Conditional", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3147_4680636f25 : ∀ (p q r : Prop), (p ∧ q → r) ↔ ((p → q) → (p → r)) := by
  intro p q r
  constructor
  · intro h hpq hp
    exact h ⟨hp, hpq hp⟩
  · intro h hpq
    exact h (fun _ => hpq.2) hpq.1
