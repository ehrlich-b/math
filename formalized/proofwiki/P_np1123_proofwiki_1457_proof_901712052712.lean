module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Continuous Function on Closed Interval is Uniformly Continuous\"", "url": "https://proofwiki.org/wiki/Continuous_Function_on_Closed_Interval_is_Uniformly_Continuous"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ph8d1x81.lean"], "exit": 0}, "proof_sha256": "90171205271222fa327fa2b7bc5c8f27c76882302ed9ef4860579fe32a87f8ff", "stored_at": "2026-11-24T14:00:31+00:00"}
-/

public section

/--
Let $\closedint a b$ be a [[Definition:Closed Real Interval|closed real interval]].
Let $f: \closedint a b \to \R$ be a [[Definition:Continuous Real Function|continuous function]].
Then $f$ is [[Definition:Uniformly Continuous Real Function|uniformly continuous]] on $\closedint a b$.

Citation: {"source": "ProofWiki, \"Continuous Function on Closed Interval is Uniformly Continuous\"", "url": "https://proofwiki.org/wiki/Continuous_Function_on_Closed_Interval_is_Uniformly_Continuous", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1457_f98217c28c : ∀ (a b : ℝ) (f : Set.Icc a b → ℝ), Continuous f → UniformContinuous f := by
  exact fun a b f hf => CompactSpace.uniformContinuous_of_continuous hf
