module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sequence of Powers of Reciprocals is Null Sequence\"", "url": "https://proofwiki.org/wiki/Sequence_of_Powers_of_Reciprocals_is_Null_Sequence"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-tlvcu05a.lean"], "exit": 0}, "proof_sha256": "43fef7a717e936365ffd324b4fb40fbd78849bbfa8b9bd9b678f24258da066cc", "stored_at": "2026-11-24T17:00:43+00:00"}
-/

public section

/--
Let $r \in \Q_{>0}$ be a [[Definition:Strictly Positive Rational Number|strictly positive rational number]].
Let $\sequence {x_n}$ be the [[Definition:Real Sequence|sequence in $\R$]] defined as:
: $x_n = \dfrac 1 {n^r}$
Then $\sequence {x_n}$ is a [[Definition:Null Sequence (Analysis)|null sequence]].

Citation: {"source": "ProofWiki, \"Sequence of Powers of Reciprocals is Null Sequence\"", "url": "https://proofwiki.org/wiki/Sequence_of_Powers_of_Reciprocals_is_Null_Sequence", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1145_daa8f5581d : ∀ r : ℚ, 0 < r → Filter.Tendsto (fun n : ℕ => 1 / Real.rpow (n : ℝ) (r : ℝ)) Filter.atTop (nhds 0) := by
  intro r hr
  have hnat :=
    ((tendsto_rpow_atTop (show 0 < (r : ℝ) by exact_mod_cast hr)).inv_tendsto_atTop).comp
      (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop)
  change Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (r : ℝ))⁻¹) Filter.atTop (nhds 0) at hnat
  simpa [one_div] using hnat
