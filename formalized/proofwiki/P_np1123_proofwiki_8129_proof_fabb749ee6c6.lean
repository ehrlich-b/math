module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Simpson's Formulas/Cosine by Sine\"", "url": "https://proofwiki.org/wiki/Simpson's_Formulas/Cosine_by_Sine"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6d8f3ghl.lean"], "exit": 0}, "proof_sha256": "fabb749ee6c60060362c1987beccd562eab81b873d019faab6de3ea0cfb80af4", "stored_at": "2026-11-24T13:00:35+00:00"}
-/

public section

/--
:$\cos \alpha \sin \beta = \dfrac {\map \sin {\alpha + \beta} - \map \sin {\alpha - \beta} } 2$

Citation: {"source": "ProofWiki, \"Simpson's Formulas/Cosine by Sine\"", "url": "https://proofwiki.org/wiki/Simpson's_Formulas/Cosine_by_Sine", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8129_3025a55b4e : ∀ α β : ℝ, Real.cos α * Real.sin β = (Real.sin (α + β) - Real.sin (α - β)) / 2 := by
  intro α β
  rw [Real.sin_add, Real.sin_sub]
  ring
