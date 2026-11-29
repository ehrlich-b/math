module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Biconditional Elimination/Proof Rule\"", "url": "https://proofwiki.org/wiki/Biconditional_Elimination/Proof_Rule"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-2odzrrgv.lean"], "exit": 0}, "proof_sha256": "d333be32c94beafe60872960a9ad99b0089f3f6aa83db49e1e918ee2790ef9c8", "stored_at": "2026-11-24T12:00:42+00:00"}
-/

public section

/--
:$(1): \quad$ If we can conclude $\phi \iff \psi$, then we may infer $\phi \implies \psi$.
:$(2): \quad$ If we can conclude $\phi \iff \psi$, then we may infer $\psi \implies \phi$.

Citation: {"source": "ProofWiki, \"Biconditional Elimination/Proof Rule\"", "url": "https://proofwiki.org/wiki/Biconditional_Elimination/Proof_Rule", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11441_a8b88d3ede : ∀ (φ ψ : Prop), (φ ↔ ψ) → (φ → ψ) ∧ (ψ → φ) := by
  intro φ ψ h
  exact ⟨h.mp, h.mpr⟩
