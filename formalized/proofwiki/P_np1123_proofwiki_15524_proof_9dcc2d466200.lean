module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Equivalence of Definitions of Local Ring Homomorphism\"", "url": "https://proofwiki.org/wiki/Equivalence_of_Definitions_of_Local_Ring_Homomorphism"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-nw32z3sa.lean"], "exit": 0}, "proof_sha256": "9dcc2d466200c050ec9d50369817e0baa8eb59374a7ff522761b8a86f0a21b13", "stored_at": "2026-11-24T17:00:44+00:00"}
-/

public section

/--
Let $(A, \mathfrak m)$ and $(B, \mathfrak n)$ be [[Definition:Commutative Local Ring|commutative local rings]].
Let $f : A \to B$ be a [[Definition:Unital Ring Homomorphism|unital ring homomorphism]].
{{TFAE|def = Local Ring Homomorphism}}

Citation: {"source": "ProofWiki, \"Equivalence of Definitions of Local Ring Homomorphism\"", "url": "https://proofwiki.org/wiki/Equivalence_of_Definitions_of_Local_Ring_Homomorphism", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15524_c59013843e : ∀ (A B : Type*) [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (f : A →+* B), ((∀ a : A, a ∈ IsLocalRing.maximalIdeal A → f a ∈ IsLocalRing.maximalIdeal B) ↔ (∀ a : A, (f a ∈ IsLocalRing.maximalIdeal B ↔ a ∈ IsLocalRing.maximalIdeal A))) ∧ (((∀ a : A, (f a ∈ IsLocalRing.maximalIdeal B ↔ a ∈ IsLocalRing.maximalIdeal A)) ↔ (∀ a : A, IsUnit (f a) → IsUnit a)) ∧ ((∀ a : A, IsUnit (f a) → IsUnit a) ↔ IsLocalHom f)) := by
  intro A B _ _ _ _ f
  constructor
  · constructor
    · intro h a
      constructor
      · intro hf
        by_contra hna
        have hua : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp hna
        exact (IsLocalRing.notMem_maximalIdeal.mpr (hua.map f)) hf
      · exact h a
    · intro h a ha
      exact (h a).2 ha
  · constructor
    · constructor
      · intro h a hf
        have hnfb : f a ∉ IsLocalRing.maximalIdeal B :=
          IsLocalRing.notMem_maximalIdeal.mpr hf
        have hna : a ∉ IsLocalRing.maximalIdeal A := fun ha => hnfb ((h a).2 ha)
        exact IsLocalRing.notMem_maximalIdeal.mp hna
      · intro h a
        constructor
        · intro ha
          by_contra hna
          have hua : IsUnit a := IsLocalRing.notMem_maximalIdeal.mp hna
          exact (IsLocalRing.notMem_maximalIdeal.mpr (hua.map f)) ha
        · intro ha
          by_contra hnfb
          have hf : IsUnit (f a) := IsLocalRing.notMem_maximalIdeal.mp hnfb
          exact (IsLocalRing.notMem_maximalIdeal.mpr (h a hf)) ha
    · exact ⟨fun h => ⟨h⟩, fun h a => h.map_nonunit a⟩
