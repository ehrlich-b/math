module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Locally Path-Connected Space is Locally Connected\"", "url": "https://proofwiki.org/wiki/Locally_Path-Connected_Space_is_Locally_Connected"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-56djk5fx.lean"], "exit": 0}, "proof_sha256": "cfd6d130a3ffd32c8510ffa5413cc875099b59ad00779a047bbca5b858197949", "stored_at": "2026-11-24T13:00:27+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Topological Space|topological space]] which is [[Definition:Locally Path-Connected Space|locally path-connected]].
Then $T$ is also [[Definition:Locally Connected Space|locally connected]].

Citation: {"source": "ProofWiki, \"Locally Path-Connected Space is Locally Connected\"", "url": "https://proofwiki.org/wiki/Locally_Path-Connected_Space_is_Locally_Connected", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2936_f5480053fb : ∀ (S : Type*) [TopologicalSpace S] [LocallyPathConnectedSpace S], LocallyConnectedSpace S := by
  intro S
  infer_instance
