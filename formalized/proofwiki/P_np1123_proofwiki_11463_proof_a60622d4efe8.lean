module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Slope of Secant\"", "url": "https://proofwiki.org/wiki/Slope_of_Secant"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5fbsuot2.lean"], "exit": 0}, "proof_sha256": "a60622d4efe8ee1a847cdb3e25d62b1d5b1028264f3ee1c82edceaa4cd3c4968", "stored_at": "2026-11-24T15:00:57+00:00"}
-/

public section

/--
Let $f: \R \to \R$ be a [[Definition:Real Function|real function]].
Let the [[Definition:Graph of Mapping|graph]] of $f$ be depicted on a [[Definition:Cartesian Plane|Cartesian plane]].
:[[File:SecantToCurve.png|400px]]
Let $AB$ be a [[Definition:Secant of Curve|secant]] of $f$ where:
:$A = \tuple {x, \map f x}$
:$A = \tuple {x + h, \map f {x + h} }$
Then the [[Definition:Slope of Straight Line|slope]] of $AB$ is given by:
:$\dfrac {\map f {x + h} - \map f x} h$

Citation: {"source": "ProofWiki, \"Slope of Secant\"", "url": "https://proofwiki.org/wiki/Slope_of_Secant", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11463_fb6caa4fa9 : ∀ (f : ℝ → ℝ) (x h m : ℝ), h ≠ 0 → f (x + h) - f x = m * h → m = (f (x + h) - f x) / h := by
  intro f x h m hh heq; rw [heq]; field_simp [hh]
