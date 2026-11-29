module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Uncountable Discrete Space is not Separable\"", "url": "https://proofwiki.org/wiki/Uncountable_Discrete_Space_is_not_Separable"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-kykxk141.lean"], "exit": 0}, "proof_sha256": "a4f23ed8f908abdf59637bfdf5fcb0272b5c706a05cc804d16d374a171bb746d", "stored_at": "2026-11-24T13:00:39+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be an [[Definition:Uncountable Discrete Topology|uncountable discrete topological space]].
Then $T$ is not [[Definition:Separable Space|separable]].

Citation: {"source": "ProofWiki, \"Uncountable Discrete Space is not Separable\"", "url": "https://proofwiki.org/wiki/Uncountable_Discrete_Space_is_not_Separable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3027_36cbf339a3 : ∀ (S : Type*) [TopologicalSpace S] [DiscreteTopology S] [Uncountable S], ¬ TopologicalSpace.SeparableSpace S := by
  intro S _ _ _ h
  exact not_countable (TopologicalSpace.separableSpace_iff_countable.mp h)
