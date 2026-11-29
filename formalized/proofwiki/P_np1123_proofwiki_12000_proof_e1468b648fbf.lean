module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Archimedes' Limits to Value of Pi\"", "url": "https://proofwiki.org/wiki/Archimedes'_Limits_to_Value_of_Pi"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ks0gq7w7.lean"], "exit": 0}, "proof_sha256": "e1468b648fbfe29470288368a4cf3d33c25298ea223d2afff34bde94037a541f", "stored_at": "2026-11-24T15:01:16+00:00"}
-/

public section

/--
The value of $\pi$ lies between $3 \frac {10} {71}$ and $3 \frac 1 7$:
:$3 \dfrac {10} {71} < \pi < 3 \dfrac 1 7$

Citation: {"source": "ProofWiki, \"Archimedes' Limits to Value of Pi\"", "url": "https://proofwiki.org/wiki/Archimedes'_Limits_to_Value_of_Pi", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12000_b74d7a9d31 : (3 : ℝ) + 10 / 71 < Real.pi ∧ Real.pi < 3 + 1 / 7 := by
  constructor <;> linarith [Real.pi_gt_d4, Real.pi_lt_d4]
