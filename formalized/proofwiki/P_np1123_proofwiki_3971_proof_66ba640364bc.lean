module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sum of Arcsecant and Arccosecant\"", "url": "https://proofwiki.org/wiki/Sum_of_Arcsecant_and_Arccosecant"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-49stpd5e.lean"], "exit": 0}, "proof_sha256": "66ba640364bc10146aeeb81dd77823ac56f257d2466d2021fa5107119e60c4ab", "stored_at": "2026-11-24T15:01:06+00:00"}
-/

public section

/--
Let $x \in \R$ be a [[Definition:Real Number|real number]] such that $\left|{x}\right| \ge 1$.
Then:
: $\operatorname{arcsec} x + \operatorname{arccsc} x = \dfrac \pi 2$
where $\operatorname{arcsec}$ and $\operatorname{arccsc}$ denote [[Definition:Arcsecant|arcsecant]] and [[Definition:Arccosecant|arccosecant]] respectively.

Citation: {"source": "ProofWiki, \"Sum of Arcsecant and Arccosecant\"", "url": "https://proofwiki.org/wiki/Sum_of_Arcsecant_and_Arccosecant", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3971_5593882115 : ∀ x : ℝ, |x| ≥ 1 → Real.arccos (x⁻¹) + Real.arcsin (x⁻¹) = Real.pi / 2 := by
  intro x _
  simp [Real.arccos]
