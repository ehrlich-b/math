module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Minimal Polynomial is Irreducible\"", "url": "https://proofwiki.org/wiki/Minimal_Polynomial_is_Irreducible"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-iiyxxdfs.lean"], "exit": 0}, "proof_sha256": "3e77fa9a770e6cbcd66a806f579203da507559bd974a5f5ed976a1cc060833f7", "stored_at": "2026-11-24T16:01:04+00:00"}
-/

public section

/--
Let $L / K$ be a [[Definition:Field Extension|field extension]].
Let $\alpha \in L$ be [[Definition:Algebraic over Field|algebraic]] over $K$.
Then the [[Definition:Minimal Polynomial|minimal polynomial]] in $\alpha$ over $K$ is [[Definition:Unique|unique]] and [[Definition:Irreducible Polynomial|irreducible]].

Citation: {"source": "ProofWiki, \"Minimal Polynomial is Irreducible\"", "url": "https://proofwiki.org/wiki/Minimal_Polynomial_is_Irreducible", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3617_79e6d0309e : ∀ (K L : Type*) [Field K] [Field L] [Algebra K L] (α : L),
    IsAlgebraic K α →
      ∃! p : Polynomial K,
        p.Monic ∧ p.eval₂ (algebraMap K L) α = 0 ∧ Irreducible p := by
  intro K L _ _ _ α hα
  have hα' : IsIntegral K α := hα.isIntegral
  refine ⟨minpoly K α, ⟨minpoly.monic hα', ?_, minpoly.irreducible hα'⟩, ?_⟩
  · simpa [Polynomial.aeval_def] using minpoly.aeval K α
  · intro q hq
    rcases hq with ⟨hqmonic, hqroot, hqirr⟩
    exact minpoly.eq_of_irreducible_of_monic hqirr
      (by simpa [Polynomial.aeval_def] using hqroot) hqmonic
