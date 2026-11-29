module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Metric Space is T5\"", "url": "https://proofwiki.org/wiki/Metric_Space_is_T5"}
Model: gpt-6-luna
Run ID: chunk-1124-062703-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5_8xp2st.lean"], "exit": 0}, "proof_sha256": "7f0422ebfb07a1ce67a27e66292832cb5a079174349443650b77ca247d430f02", "stored_at": "2026-11-24T12:00:46+00:00"}
-/

public section

/--
Let $M = \struct {A, d}$ be a [[Definition:Metric Space|metric space]].
Then $M$ is a [[Definition:T5 Space|$T_5$ space]].

Citation: {"source": "ProofWiki, \"Metric Space is T5\"", "url": "https://proofwiki.org/wiki/Metric_Space_is_T5", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2969_6820c384ab : ∀ (A : Type*) [MetricSpace A], T5Space A := by
  intro A
  infer_instance
