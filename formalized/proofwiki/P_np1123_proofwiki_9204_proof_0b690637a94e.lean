module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Square of Hyperbolic Cotangent Function\"", "url": "https://proofwiki.org/wiki/Primitive_of_Square_of_Hyperbolic_Cotangent_Function"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-gr0surlk.lean"], "exit": 0}, "proof_sha256": "0b690637a94e140d202a2da4d3ca76b050390bd7f75f630702d48a654b9fb9f1", "stored_at": "2026-11-24T16:00:59+00:00"}
-/

public section

/--
:$\displaystyle \int \coth^2 x \rd x = x - \coth x + C$
where $C$ is an [[Definition:Arbitrary Constant (Calculus)|arbitrary constant]].

Citation: {"source": "ProofWiki, \"Primitive of Square of Hyperbolic Cotangent Function\"", "url": "https://proofwiki.org/wiki/Primitive_of_Square_of_Hyperbolic_Cotangent_Function", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9204_d8c819b4b3 : ∀ (C x : ℝ), x ≠ 0 →
    HasDerivAt (fun y : ℝ => y - Real.cosh y / Real.sinh y + C)
      ((Real.cosh x / Real.sinh x) ^ 2) x := by
  intro C x hx
  have hs : Real.sinh x ≠ 0 := (Real.sinh_ne_zero).2 hx
  have h := ((hasDerivAt_id x).sub ((Real.hasDerivAt_cosh x).div
    (Real.hasDerivAt_sinh x) hs)).add_const C
  have heq :
      1 - ((Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x) / Real.sinh x ^ 2) =
        (Real.cosh x / Real.sinh x) ^ 2 := by
    field_simp [hs]
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  simpa [heq] using h
