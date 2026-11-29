module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Self-Distributive Law for Conditional/Formulation 2\"", "url": "https://proofwiki.org/wiki/Self-Distributive_Law_for_Conditional/Formulation_2"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-z52wy95_.lean"], "exit": 0}, "proof_sha256": "ea138b16c4e7e1da3a210cbdac497f6ca68b7611aa3c2d32e0e483f53f3e55f8", "stored_at": "2026-11-24T14:00:27+00:00"}
-/

public section

/--
:$\vdash \paren {p \implies \paren {q \implies r} } \iff \paren {\paren {p \implies q} \implies \paren {p \implies r} }$

Citation: {"source": "ProofWiki, \"Self-Distributive Law for Conditional/Formulation 2\"", "url": "https://proofwiki.org/wiki/Self-Distributive_Law_for_Conditional/Formulation_2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6439_6195c42c41 : ∀ (p q r : Prop), (p → q → r) ↔ ((p → q) → (p → r)) := by
  intro p q r
  constructor
  · intro h hpq hp
    exact h hp (hpq hp)
  · intro h hp hq
    exact h (fun _ => hq) hp
