module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power Function on Base between Zero and One Tends to One as Power Tends to Zero/Rational Number\"", "url": "https://proofwiki.org/wiki/Power_Function_on_Base_between_Zero_and_One_Tends_to_One_as_Power_Tends_to_Zero/Rational_Number"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-tbyqyvth.lean"], "exit": 0}, "proof_sha256": "52a34d998c96cf2ba44962baaab91f3be65aec792184f07a6f44426dac642ad5", "stored_at": "2026-11-24T15:00:54+00:00"}
-/

public section

/--
Let $a \in \R_{> 0}$ be a [[Definition:Strictly Positive Real Number|strictly positive real number]] such that $0 < a < 1$.
Let $f: \Q \to \R$ be the [[Definition:Real-Valued Function|real-valued function]] defined as:
:$\map f r = a^r$
where $a^r$ denotes [[Definition:Rational Power|$a$ to the power of $r$]].
Then:
:$\displaystyle \lim_{r \mathop \to 0} \map f r = 1$

Citation: {"source": "ProofWiki, \"Power Function on Base between Zero and One Tends to One as Power Tends to Zero/Rational Number\"", "url": "https://proofwiki.org/wiki/Power_Function_on_Base_between_Zero_and_One_Tends_to_One_as_Power_Tends_to_Zero/Rational_Number", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12233_c16129587a : ∀ a : ℝ, 0 < a → a < 1 → Filter.Tendsto (fun r : ℚ => a ^ (r : ℝ)) (nhds (0 : ℚ)) (nhds (1 : ℝ)) := by
  intro a ha hlt
  have hc : Continuous (fun r : ℚ => Real.exp ((r : ℝ) * Real.log a)) := by fun_prop
  simpa [Real.rpow_def_of_pos ha, mul_comm] using
    (hc.continuousAt (x := (0 : ℚ))).tendsto
