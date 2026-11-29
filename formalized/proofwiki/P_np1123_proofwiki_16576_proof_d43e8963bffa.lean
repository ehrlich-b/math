module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Minimum Rule for Real Sequences\"", "url": "https://proofwiki.org/wiki/Minimum_Rule_for_Real_Sequences"}
Model: gpt-6-luna
Run ID: chunk-1124-062703-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-e778v8_0.lean"], "exit": 0}, "proof_sha256": "d43e8963bffac100da88a83c0865b6bf9a694fccb5f467fd760fdfc9ce4e32ee", "stored_at": "2026-11-24T12:00:46+00:00"}
-/

public section

/--
:$\displaystyle \lim_{n \mathop \to \infty} \min \set {x_n, y_n} = \min \set {l, m}$

Citation: {"source": "ProofWiki, \"Minimum Rule for Real Sequences\"", "url": "https://proofwiki.org/wiki/Minimum_Rule_for_Real_Sequences", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16576_7c34d76a0e : ∀ (x y : ℕ → ℝ) (l m : ℝ),
    Filter.Tendsto x Filter.atTop (nhds l) →
    Filter.Tendsto y Filter.atTop (nhds m) →
    Filter.Tendsto (fun n => min (x n) (y n)) Filter.atTop (nhds (min l m)) := by
  intro x y l m hx hy
  exact (continuous_min.continuousAt.tendsto).comp (Filter.Tendsto.prodMk_nhds hx hy)
