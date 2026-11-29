module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Polynomial X^2 + 1 is Irreducible in Ring of Real Polynomials\"", "url": "https://proofwiki.org/wiki/Polynomial_X^2_+_1_is_Irreducible_in_Ring_of_Real_Polynomials"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6kkrap6l.lean"], "exit": 0}, "proof_sha256": "8911c655aecbf3f127b7d7e6792f4803ab39fc93f51c7c05efb308845b759571", "stored_at": "2026-11-24T12:00:40+00:00"}
-/

public section

/--
Let $\R \sqbrk X$ be the [[Definition:Ring of Polynomials in Ring Element|ring of polynomials]] in $X$ over the [[Definition:Real Number|real numbers]] $\R$.
Then the [[Definition:Polynomial in Ring Element|polynomial]] $X^2 + 1$ is an [[Definition:Irreducible Element of Ring|irreducible element]] of $\R \sqbrk X$.

Citation: {"source": "ProofWiki, \"Polynomial X^2 + 1 is Irreducible in Ring of Real Polynomials\"", "url": "https://proofwiki.org/wiki/Polynomial_X^2_+_1_is_Irreducible_in_Ring_of_Real_Polynomials", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17263_8ab3e9b411 : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℝ) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · norm_num [show (1 : Polynomial ℝ) = Polynomial.C (1 : ℝ) by simp,
      Polynomial.natDegree_X_pow_add_C]
  · intro x hx
    have hx' : x ^ 2 + 1 = 0 := by
      simpa using hx.eq_zero
    nlinarith [sq_nonneg x]
