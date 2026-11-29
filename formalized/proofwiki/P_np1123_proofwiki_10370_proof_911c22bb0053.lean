module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Lower Bound of Natural Logarithm\"", "url": "https://proofwiki.org/wiki/Lower_Bound_of_Natural_Logarithm"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6145x564.lean"], "exit": 0}, "proof_sha256": "911c22bb005342757903271b1683255be4573242feb7ae2e125bd072d1ad7b8d", "stored_at": "2026-11-24T16:01:09+00:00"}
-/

public section

/--
:$\forall x \in \R_{>0}: 1 - \dfrac 1 x \le \ln x$
where $\ln x$ denotes the [[Definition:Natural Logarithm|natural logarithm]] of $x$.

Citation: {"source": "ProofWiki, \"Lower Bound of Natural Logarithm\"", "url": "https://proofwiki.org/wiki/Lower_Bound_of_Natural_Logarithm", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10370_4185495809 : ∀ x : ℝ, 0 < x → 1 - 1 / x ≤ Real.log x := by
  intro x hx
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith [one_div x]
