module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Quadratic Irrational is Root of Quadratic Equation\"", "url": "https://proofwiki.org/wiki/Quadratic_Irrational_is_Root_of_Quadratic_Equation"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-yy467kjx.lean"], "exit": 0}, "proof_sha256": "8833b53c8a23e324e6409387b7439875738f2b9d23feeb11190b7aeab32c914f", "stored_at": "2026-11-24T15:00:56+00:00"}
-/

public section

/--
Let $x$ be a [[Definition:Quadratic Irrational|quadratic irrational]].
Then $x$ is a [[Definition:Root of Polynomial|solution]] to a [[Definition:Quadratic Equation|quadratic equation]] with [[Definition:Rational Number|rational]] [[Definition:Coefficient|coefficients]].

Citation: {"source": "ProofWiki, \"Quadratic Irrational is Root of Quadratic Equation\"", "url": "https://proofwiki.org/wiki/Quadratic_Irrational_is_Root_of_Quadratic_Equation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1616_2b0827e676 : ∀ x : ℝ, (∃ p : Polynomial ℚ, Irreducible p ∧ p.natDegree = 2 ∧ Polynomial.aeval x p = 0) → ∃ p : Polynomial ℚ, p.natDegree = 2 ∧ Polynomial.aeval x p = 0 := by
  rintro x ⟨p, _, hdeg, hroot⟩
  exact ⟨p, hdeg, hroot⟩
