module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Polynomials Closed under Addition/Polynomials over Integral Domain\"", "url": "https://proofwiki.org/wiki/Polynomials_Closed_under_Addition/Polynomials_over_Integral_Domain"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ivw2mf_a.lean"], "exit": 0}, "proof_sha256": "55b76abc8185dbe8d126715509cafdb955129461bb35b05f97b832c55ed612ee", "stored_at": "2026-11-24T12:00:44+00:00"}
-/

public section

/--
Let $\left({R, +, \circ}\right)$ be a [[Definition:Commutative Ring with Unity|commutative ring with unity]].
Let $\left({D, +, \circ}\right)$ be an [[Definition:Subdomain|integral subdomain]] of $R$.
Then $\forall x \in R$, the set $D \left[{x}\right]$ of [[Definition:Polynomial over Integral Domain|polynomials in $x$ over $D$]] is [[Definition:Closed Algebraic Structure|closed]] under the operation $+$.

Citation: {"source": "ProofWiki, \"Polynomials Closed under Addition/Polynomials over Integral Domain\"", "url": "https://proofwiki.org/wiki/Polynomials_Closed_under_Addition/Polynomials_over_Integral_Domain", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7374_2760d37b19 : ∀ {R : Type*} [CommRing R] (D : Subring R) [IsDomain D] (x a b : R), a ∈ Subring.closure ((D : Set R) ∪ {x}) → b ∈ Subring.closure ((D : Set R) ∪ {x}) → a + b ∈ Subring.closure ((D : Set R) ∪ {x}) := by
  intro R _ D _ x a b ha hb
  exact (Subring.closure _).add_mem ha hb
