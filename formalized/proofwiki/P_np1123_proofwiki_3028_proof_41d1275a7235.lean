module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Uncountable Discrete Space is not Second-Countable\"", "url": "https://proofwiki.org/wiki/Uncountable_Discrete_Space_is_not_Second-Countable"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-e38txbhq.lean"], "exit": 0}, "proof_sha256": "41d1275a723579ca6aa178cf85440275086df364267206972f7272ec40b85382", "stored_at": "2026-11-24T16:00:54+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be an [[Definition:Uncountable Discrete Topology|uncountable discrete topological space]].
Then $T$ is not [[Definition:Second-Countable Space|second-countable]].

Citation: {"source": "ProofWiki, \"Uncountable Discrete Space is not Second-Countable\"", "url": "https://proofwiki.org/wiki/Uncountable_Discrete_Space_is_not_Second-Countable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3028_9993649ffa : ∀ (S : Type*) [TopologicalSpace S] [DiscreteTopology S], ¬ Countable S → ¬ SecondCountableTopology S := by
  intro S _ _ h hsc
  exact h (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
