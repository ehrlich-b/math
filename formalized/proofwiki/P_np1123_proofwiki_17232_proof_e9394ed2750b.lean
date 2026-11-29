module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Non-Field Integral Domain has Infinite Number of Ideals\"", "url": "https://proofwiki.org/wiki/Non-Field_Integral_Domain_has_Infinite_Number_of_Ideals"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-anqcsgpt.lean"], "exit": 0}, "proof_sha256": "e9394ed2750b3c1133b42ed305dcf29665876ae1363075d7a470613bc432d1a6", "stored_at": "2026-11-24T15:01:19+00:00"}
-/

public section

/--
Let $\struct {D, +, \circ}$ be an [[Definition:Integral Domain|integral domain]] which is not a [[Definition:Field (Abstract Algebra)|field]].
Then $\struct {D, +, \circ}$ has an [[Definition:Infinite Set|infinite number]] of [[Definition:Distinct Elements|distinct]] [[Definition:Ideal of Ring|ideals]].

Citation: {"source": "ProofWiki, \"Non-Field Integral Domain has Infinite Number of Ideals\"", "url": "https://proofwiki.org/wiki/Non-Field_Integral_Domain_has_Infinite_Number_of_Ideals", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17232_7ceb6a7155 : ∀ (D : Type*) [CommRing D] [IsDomain D], ¬ IsField D → Infinite (Ideal D) := by
  intro D _ _ hf
  classical
  obtain ⟨a, ha0, haunit⟩ := Ring.exists_not_isUnit_of_not_isField hf
  let f : ℕ → Ideal D := fun n => Ideal.span ({a ^ n} : Set D)
  have hstep (n : ℕ) : f (n + 1) < f n := by
    simpa [f, pow_succ] using
      (Ideal.factors_decreasing (a ^ n) a (pow_ne_zero n ha0) haunit)
  exact (Set.infinite_range_of_injective (strictAnti_nat_of_succ_lt hstep).injective).to_type
