module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Proper Ideal iff Quotient Ring is Nontrivial\"", "url": "https://proofwiki.org/wiki/Proper_Ideal_iff_Quotient_Ring_is_Nontrivial"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-pk3b7f8_.lean"], "exit": 0}, "proof_sha256": "a455fc56791644981807b81ee69c6a197bab067d2c0c6280134160e0eb182ee6", "stored_at": "2026-11-24T16:01:02+00:00"}
-/

public section

/--
Let $A$ be a [[Definition:Commutative Ring|commutative ring]].
Let $\mathfrak a \subseteq A$ be an [[Definition:Ideal of Ring|ideal]].
{{TFAE}}
:$(1): \quad \mathfrak a$ is a [[Definition:Proper Ideal of Ring|proper ideal]]
:$(2): \quad$ The [[Definition:Quotient Ring|quotient ring]] $A / \mathfrak a$ is [[Definition:Nontrivial Ring|nontrivial ring]]

Citation: {"source": "ProofWiki, \"Proper Ideal iff Quotient Ring is Nontrivial\"", "url": "https://proofwiki.org/wiki/Proper_Ideal_iff_Quotient_Ring_is_Nontrivial", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15396_f56e5e5497 : ∀ (A : Type*) [CommRing A] (I : Ideal A), I ≠ ⊤ ↔ (0 : A ⧸ I) ≠ 1 := by
  intro A _ I
  constructor
  · rintro h h0
    exact h ((Ideal.eq_top_iff_one I).2 <|
      Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h0.symm))
  · rintro h htop
    apply h
    simpa using (Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.eq_top_iff_one I).1 htop)).symm
