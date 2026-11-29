module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Measure is Countably Subadditive\"", "url": "https://proofwiki.org/wiki/Measure_is_Countably_Subadditive"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-l9pdf9u3.lean"], "exit": 0}, "proof_sha256": "7c5f4db45d9bcb8ed0be3fff87242beb80a7742547cfe46297c2c5c523854537", "stored_at": "2026-11-24T15:01:07+00:00"}
-/

public section

/--
Let $\left({X, \Sigma, \mu}\right)$ be a [[Definition:Measure Space|measure space]].
Then $\mu$ is a [[Definition:Countably Subadditive Function|countably subadditive function]].

Citation: {"source": "ProofWiki, \"Measure is Countably Subadditive\"", "url": "https://proofwiki.org/wiki/Measure_is_Countably_Subadditive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4526_80d2e5d6d0 : ∀ {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X) (s : ℕ → Set X), μ (⋃ n, s n) ≤ ∑' n, μ (s n) := by
  intro _ _ μ s
  exact MeasureTheory.measure_iUnion_le s
