module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Real Function is Convex iff Derivative is Increasing\"", "url": "https://proofwiki.org/wiki/Real_Function_is_Convex_iff_Derivative_is_Increasing"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-oobvh1qk.lean"], "exit": 0}, "proof_sha256": "786d7456af9a5b2da35ec849a6486f4556ad65877b4934e5e50020130f5e4477", "stored_at": "2026-11-24T12:00:39+00:00"}
-/

public section

/--
Let $f$ be a [[Definition:Real Function|real function]] which is [[Definition:Differentiable on Interval|differentiable]] on the [[Definition:Open Real Interval|open interval]] $\openint a b$.
Then:
:$f$ is [[Definition:Convex Real Function|convex]] on $\openint a b$
{{iff}}:
:its [[Definition:Derivative on Interval|derivative]] $f'$ is [[Definition:Increasing Real Function|increasing]] on $\openint a b$.
Thus the intuitive result that a [[Definition:Convex Real Function|convex function]] "gets steeper".

Citation: {"source": "ProofWiki, \"Real Function is Convex iff Derivative is Increasing\"", "url": "https://proofwiki.org/wiki/Real_Function_is_Convex_iff_Derivative_is_Increasing", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1285_79eca8bc57 : ∀ (a b : ℝ) (f : ℝ → ℝ), DifferentiableOn ℝ f (Set.Ioo a b) → (ConvexOn ℝ (Set.Ioo a b) f ↔ MonotoneOn (deriv f) (Set.Ioo a b)) := by
  intro a b f hf
  constructor
  · intro hfc
    apply hfc.monotoneOn_deriv
    intro x hx
    exact hf.differentiableAt (isOpen_Ioo.mem_nhds hx)
  · intro hmono
    exact MonotoneOn.convexOn_of_deriv (convex_Ioo a b) hf.continuousOn
      (by simpa only [interior_Ioo] using hf)
      (by simpa only [interior_Ioo] using hmono)
