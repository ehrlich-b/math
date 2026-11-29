module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Disjunction has no Inverse\"", "url": "https://proofwiki.org/wiki/Disjunction_has_no_Inverse"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-szvk98q6.lean"], "exit": 0}, "proof_sha256": "dc6744691c6e60de71ba4de420733da3d29044129c41c57c7330c659227c0931", "stored_at": "2026-11-24T15:01:10+00:00"}
-/

public section

/--
Let $\lor$ denote the [[Definition:Disjunction|disjunction operation]] of [[Definition:Propositional Logic|propositional logic]].
Then there exists no [[Definition:Binary Logical Connective|binary logical connective]] $\circ$ such that:
:$(1): \quad \forall p, q \in \left\{{T, F}\right\}: \left({p \lor q}\right) \circ q = p$

Citation: {"source": "ProofWiki, \"Disjunction has no Inverse\"", "url": "https://proofwiki.org/wiki/Disjunction_has_no_Inverse", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7185_71c2b9cb03 : ¬ ∃ f : Prop → Prop → Prop, ∀ p q : Prop, (f (p ∨ q) q ↔ p) := by
  rintro ⟨f, hf⟩
  have h₁ : f True True := by simpa using (hf True True).mpr True.intro
  have h₂ : ¬ f True True := by
    intro h
    exact (hf False True).mp (by simpa using h)
  exact h₂ h₁
