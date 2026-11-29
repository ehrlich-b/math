module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Continuous Implies Locally Bounded\"", "url": "https://proofwiki.org/wiki/Continuous_Implies_Locally_Bounded"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-95rjdzk7.lean"], "exit": 0}, "proof_sha256": "61321604452b215e9b0509d95ef3fef4d3ddbc81c4cb3f1eda3f115f2791a94b", "stored_at": "2026-11-24T14:00:24+00:00"}
-/

public section

/--
Let $X$ be a [[Definition:Topological Space|topological space]].
Let $M$ be a [[Definition:Metric Space|metric space]].
Let $f: X \to M$ be [[Definition:Continuous Mapping|continuous]].
Then $f$ is [[Definition:Locally Bounded Mapping|locally bounded]].

Citation: {"source": "ProofWiki, \"Continuous Implies Locally Bounded\"", "url": "https://proofwiki.org/wiki/Continuous_Implies_Locally_Bounded", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14006_3495c8ac97 : ∀ (X : Type*) (M : Type*) [TopologicalSpace X] [MetricSpace M] (f : X → M), Continuous f → ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ C : ℝ, ∀ y z : X, y ∈ U → z ∈ U → dist (f y) (f z) ≤ C := by
  intro X M _ _ f hf x
  refine ⟨f ⁻¹' Metric.ball (f x) 1, Metric.isOpen_ball.preimage hf, ?_, 2, ?_⟩
  · simp
  · intro y z hy hz
    change dist (f y) (f x) < 1 at hy
    change dist (f z) (f x) < 1 at hz
    have hz' : dist (f x) (f z) < 1 := by simpa [dist_comm] using hz
    linarith [dist_triangle (f y) (f x) (f z)]
