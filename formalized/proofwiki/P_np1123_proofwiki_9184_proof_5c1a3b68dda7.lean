module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Limit of Tan X over X\"", "url": "https://proofwiki.org/wiki/Limit_of_Tan_X_over_X"}
Model: gpt-6-luna
Run ID: chunk-1124-055918-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3645i17v.lean"], "exit": 0}, "proof_sha256": "5c1a3b68dda74c2c3e29973a2a4f9150d20452ea0dec7d2342bd2500a422d22b", "stored_at": "2026-11-24T12:00:38+00:00"}
-/

public section

/--
:$\displaystyle \lim_{x \mathop \to 0} \frac {\tan x} x = 1$

Citation: {"source": "ProofWiki, \"Limit of Tan X over X\"", "url": "https://proofwiki.org/wiki/Limit_of_Tan_X_over_X", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9184_0b62877fe3 : Filter.Tendsto (fun x : ℝ => Real.tan x / x)
  (nhdsWithin (0 : ℝ) ({0}ᶜ : Set ℝ)) (nhds (1 : ℝ)) := by
  simpa using Real.tendsto_tan_div_nhdsNE_zero
