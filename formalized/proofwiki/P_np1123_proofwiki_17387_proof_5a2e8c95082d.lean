module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Simple Algebraic Field Extension consists of Polynomials in Algebraic Number\"", "url": "https://proofwiki.org/wiki/Simple_Algebraic_Field_Extension_consists_of_Polynomials_in_Algebraic_Number"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-277s12tg.lean"], "exit": 0}, "proof_sha256": "5a2e8c95082df303ecd1147a056eed1636918905c2fd756c1a2e3e5ad1d2b3f6", "stored_at": "2026-11-24T15:01:19+00:00"}
-/

public section

/--
Let $F$ be a [[Definition:Field (Abstract Algebra)|field]].
Let $\theta \in \C$ be [[Definition:Algebraic Number over Field|algebraic over $F$]].
Let $\map F \theta$ be the [[Definition:Simple Algebraic Field Extension|simple field extension]] of $F$ by $\theta$.
Then $\map F \theta$ consists of [[Definition:Polynomial in One Variable|polynomials]] that can be written in the form $\map f \theta$, where $\map f x$ is a [[Definition:Polynomial in One Variable|polynomial]] over $F$.

Citation: {"source": "ProofWiki, \"Simple Algebraic Field Extension consists of Polynomials in Algebraic Number\"", "url": "https://proofwiki.org/wiki/Simple_Algebraic_Field_Extension_consists_of_Polynomials_in_Algebraic_Number", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17387_76b5d4804d : ∀ (F : Type*) [Field F] [Algebra F ℂ] (θ : ℂ), IsAlgebraic F θ → ∀ x ∈ IntermediateField.adjoin F ({θ} : Set ℂ), ∃ p : Polynomial F, Polynomial.aeval θ p = x := by
  intro F _ _ θ hθ x hx
  have hx' : x ∈ (IntermediateField.adjoin F ({θ} : Set ℂ)).toSubalgebra := hx
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hθ] at hx'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  exact hx'
