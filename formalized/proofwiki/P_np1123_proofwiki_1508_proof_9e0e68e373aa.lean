module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rational Numbers form Metric Space\"", "url": "https://proofwiki.org/wiki/Rational_Numbers_form_Metric_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-82wt97af.lean"], "exit": 0}, "proof_sha256": "9e0e68e373aa1b5ec015c117dd9227972f880adb25d6a85057d9e780add8d95d", "stored_at": "2026-11-24T16:01:11+00:00"}
-/

public section

/--
Let $\Q$ be the [[Definition:Set|set]] of all [[Definition:Rational Number|rational numbers]].
Let $d: \Q \times \Q \to \R$ be defined as:
:$\map d {x_1, x_2} = \size {x_1 - x_2}$
where $\size x$ is the [[Definition:Absolute Value|absolute value]] of $x$.
Then $d$ is a [[Definition:Metric|metric]] on $\Q$ and so $\struct {\Q, d}$ is a [[Definition:Metric Space|metric space]].

Citation: {"source": "ProofWiki, \"Rational Numbers form Metric Space\"", "url": "https://proofwiki.org/wiki/Rational_Numbers_form_Metric_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1508_f93554d8b7 : ∃ m : MetricSpace ℚ, ∀ x y : ℚ, @dist ℚ m.toDist x y = |(x : ℝ) - (y : ℝ)| := by
  refine ⟨inferInstance, ?_⟩
  intro x y
  rw [dist_eq_norm, ← Rat.norm_cast_real, Real.norm_eq_abs]
  congr 1; norm_cast
