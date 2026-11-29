module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Real Inverse Hyperbolic Cosine is Strictly Increasing\"", "url": "https://proofwiki.org/wiki/Real_Inverse_Hyperbolic_Cosine_is_Strictly_Increasing"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-vw6n1qxf.lean"], "exit": 0}, "proof_sha256": "46d3793ce0558e3d16c823e9db99f53181f60fafd371b54f532469037fb2b0d6", "stored_at": "2026-11-24T12:00:32+00:00"}
-/

public section

/--
The [[Definition:Real Inverse Hyperbolic Cosine|real inverse hyperbolic cosine]] function is [[Definition:Strictly Increasing Real Function|strictly increasing]], that is:
:$\forall x, y \ge 1 : x < y \implies \cosh^{-1} x < \cosh^{-1} y$

Citation: {"source": "ProofWiki, \"Real Inverse Hyperbolic Cosine is Strictly Increasing\"", "url": "https://proofwiki.org/wiki/Real_Inverse_Hyperbolic_Cosine_is_Strictly_Increasing", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11103_d6297c8b3e : ∀ (x y : ℝ),
    1 ≤ x → 1 ≤ y → x < y → Real.arcosh x < Real.arcosh y := by
  intro x y hx hy hxy
  exact (Real.arcosh_lt_arcosh (by positivity) (by positivity)).2 hxy
