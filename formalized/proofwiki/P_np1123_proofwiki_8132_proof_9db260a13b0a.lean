module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Prosthaphaeresis Formulas/Sine minus Sine\"", "url": "https://proofwiki.org/wiki/Prosthaphaeresis_Formulas/Sine_minus_Sine"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-rf7yctmx.lean"], "exit": 0}, "proof_sha256": "9db260a13b0ab6a5d97b2da051c99b4e96854167a60a50fbce057c0f1b6d70d5", "stored_at": "2026-11-24T13:00:29+00:00"}
-/

public section

/--
:$\sin \alpha - \sin \beta = 2 \map \cos {\dfrac {\alpha + \beta} 2} \map \sin {\dfrac {\alpha - \beta} 2}$

Citation: {"source": "ProofWiki, \"Prosthaphaeresis Formulas/Sine minus Sine\"", "url": "https://proofwiki.org/wiki/Prosthaphaeresis_Formulas/Sine_minus_Sine", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8132_1333e5ca7b : ∀ α β : ℝ, Real.sin α - Real.sin β = 2 * Real.cos ((α + β) / 2) * Real.sin ((α - β) / 2) := by
  intro α β
  rw [Real.sin_sub_sin]
  ring
