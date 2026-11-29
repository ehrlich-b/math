module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cayley-Hamilton Theorem/Finitely Generated Modules\"", "url": "https://proofwiki.org/wiki/Cayley-Hamilton_Theorem/Finitely_Generated_Modules"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-72xoerzo.lean"], "exit": 0}, "proof_sha256": "c520d21e5ad6dd936a4cf720cca66c57475324a4d0fb0dea11d2923d858085ab", "stored_at": "2026-11-24T16:01:11+00:00"}
-/

public section

/--
Let $A$ be a [[Definition:Commutative and Unitary Ring|commutative ring with unity]].
Let $M$ be a [[Definition:Finitely Generated Module|finitely generated]] [[Definition:Module|$A$-module]].
Let $\mathfrak a$ be an [[Definition:Ideal of Ring|ideal]] of $A$.
Let $\phi$ be an [[Definition:Endomorphism|endomorphism]] of $M$ such that $\phi \left({M}\right) \subseteq \mathfrak a M$.
Then $\phi$ satisfies an equation of the form:
:$\phi^n + a_{n-1} \phi^{n-1} + \cdots + a_1 \phi + a_0 = 0$
with the $a_i \in \mathfrak a$.

Citation: {"source": "ProofWiki, \"Cayley-Hamilton Theorem/Finitely Generated Modules\"", "url": "https://proofwiki.org/wiki/Cayley-Hamilton_Theorem/Finitely_Generated_Modules", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15431_adc0379e72 : ∀ (A : Type*) [CommRing A] (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] (I : Ideal A) (φ : Module.End A M), (∀ x, φ x ∈ I • (⊤ : Submodule A M)) → ∃ p : Polynomial A, p.Monic ∧ (∀ i, i < p.natDegree → p.coeff i ∈ I) ∧ Polynomial.aeval φ p = 0 := by
  intro A _ M _ _ _ I φ h
  have hI : LinearMap.range φ ≤ I • (⊤ : Submodule A M) := by
    rintro _ ⟨x, rfl⟩
    exact h x
  obtain ⟨p, hmon, _, hcoeff, haeval⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero A φ I hI
  refine ⟨p, hmon, ?_, haeval⟩
  intro i hi
  exact Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hi) (hcoeff i)
