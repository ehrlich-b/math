module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Cosecant Function/Cosecant minus Cotangent Form\"", "url": "https://proofwiki.org/wiki/Primitive_of_Cosecant_Function/Cosecant_minus_Cotangent_Form"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-1zgualww.lean"], "exit": 0}, "proof_sha256": "56dfc002e9e19eb08de528764058cecc00dd12b0b016f26ec03e7725d0911da1", "stored_at": "2026-11-24T12:00:45+00:00"}
-/

public section

/--
:$\ds \int \csc x \rd x = \ln \size {\csc x - \cot x} + C$
where $\csc x - \cot x \ne 0$.

Citation: {"source": "ProofWiki, \"Primitive of Cosecant Function/Cosecant minus Cotangent Form\"", "url": "https://proofwiki.org/wiki/Primitive_of_Cosecant_Function/Cosecant_minus_Cotangent_Form", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9170_3e2a2353f0 : ∀ (C x : ℝ), (1 / Real.sin x - Real.cos x / Real.sin x ≠ 0) → HasDerivAt (fun y : ℝ => Real.log |1 / Real.sin y - Real.cos y / Real.sin y| + C) (1 / Real.sin x) x := by
  intro C x hx
  have hs : Real.sin x ≠ 0 := by
    intro h
    apply hx
    simp [h]
  have h1base := (Real.hasDerivAt_sin x).inv hs
  have h1 : HasDerivAt (fun y : ℝ => 1 / Real.sin y)
      (-Real.cos x / Real.sin x ^ 2) x := by
    exact h1base.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun y => by
      simp
  have h2 := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs
  have hc : 1 - Real.cos x ≠ 0 := by
    intro h
    apply hx
    have heq : 1 / Real.sin x - Real.cos x / Real.sin x =
        (1 - Real.cos x) / Real.sin x := by field_simp [hs]
    rw [heq, h]
    simp
  have hg : HasDerivAt (fun y : ℝ => 1 / Real.sin y - Real.cos y / Real.sin y)
      ((1 - Real.cos x) / Real.sin x ^ 2) x := by
    convert h1.sub h2 using 1
    field_simp [hs]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hcoef : ((1 - Real.cos x) / Real.sin x ^ 2) /
      (1 / Real.sin x - Real.cos x / Real.sin x) = 1 / Real.sin x := by
    field_simp [hs, hx, hc]
  convert (hg.log hx).add_const C using 1
  · simp only [Real.log_abs]
  · exact hcoef.symm
