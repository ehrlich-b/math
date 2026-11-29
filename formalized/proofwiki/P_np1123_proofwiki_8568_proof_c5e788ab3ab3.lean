module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set of Rational Numbers is not Closed in Reals\"", "url": "https://proofwiki.org/wiki/Set_of_Rational_Numbers_is_not_Closed_in_Reals"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-l6mewgw5.lean"], "exit": 0}, "proof_sha256": "c5e788ab3ab3287d97cff5832367a031643184be66bb9b5508665d7a0d44459a", "stored_at": "2026-11-24T15:01:12+00:00"}
-/

public section

/--
Let $\Q$ be the [[Definition:Set|set]] of [[Definition:Rational Number|rational numbers]].
Let $\struct {\R, \tau}$ denote the [[Definition:Real Number Line with Euclidean Topology|real number line with the usual (Euclidean) topology]].
Then $\Q$ is not [[Definition:Closed Set (Topology)|closed]] in $\R$.

Citation: {"source": "ProofWiki, \"Set of Rational Numbers is not Closed in Reals\"", "url": "https://proofwiki.org/wiki/Set_of_Rational_Numbers_is_not_Closed_in_Reals", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8568_d59ea8dda1 : ¬ IsClosed (Set.range (fun q : ℚ => (q : ℝ))) := by
  intro h
  have hdense : Set.range (fun q : ℚ => (q : ℝ)) = Set.univ := by
    rw [← h.closure_eq]
    exact Rat.denseRange_cast.closure_eq
  have hsqrt : Real.sqrt 2 ∈ Set.range (fun q : ℚ => (q : ℝ)) := by
    rw [hdense]
    simp
  exact irrational_sqrt_two hsqrt
