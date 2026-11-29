module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Intersection Measure is Measure\"", "url": "https://proofwiki.org/wiki/Intersection_Measure_is_Measure"}
Model: gpt-6-luna
Run ID: chunk-1124-055918-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6fyvael3.lean"], "exit": 0}, "proof_sha256": "75e774de5a57b9def5f3de1da3e154e7d1fd213a266f819e2a8b78d0327702b4", "stored_at": "2026-11-24T12:00:36+00:00"}
-/

public section

/--
Let $\left({X, \Sigma, \mu}\right)$ be a [[Definition:Measure Space|measure space]].
Let $F \in \Sigma$ be a [[Definition:Measurable Set|measurable set]].
Then the [[Definition:Intersection Measure|intersection measure]] $\mu_F$ is a [[Definition:Measure (Measure Theory)|measure]] on the [[Definition:Measurable Space|measurable space]] $\left({X, \Sigma}\right)$.

Citation: {"source": "ProofWiki, \"Intersection Measure is Measure\"", "url": "https://proofwiki.org/wiki/Intersection_Measure_is_Measure", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4575_47e4457cb3 : ∀ (X : Type*) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (F : Set X),
    MeasurableSet F →
      ∃ ν : MeasureTheory.Measure X, ∀ E : Set X, MeasurableSet E → ν E = μ (E ∩ F) := by
  intro X hX μ F hF
  refine ⟨μ.restrict F, fun E hE => ?_⟩
  exact MeasureTheory.Measure.restrict_apply' hF
