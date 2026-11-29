module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Separable Discrete Space is Countable\"", "url": "https://proofwiki.org/wiki/Separable_Discrete_Space_is_Countable"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3eq2kdni.lean"], "exit": 0}, "proof_sha256": "6932fe0321e25ba2a567d6dfd08cb17b38edf7fb9bb2ba04d84af99ca573a8ea", "stored_at": "2026-11-24T14:00:30+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Discrete Space|discrete]] [[Definition:Topological Space|topological space]].
Let $T$ be [[Definition:Separable Space|separable]].
Then $S$ is [[Definition:Countable Set|countable]].

Citation: {"source": "ProofWiki, \"Separable Discrete Space is Countable\"", "url": "https://proofwiki.org/wiki/Separable_Discrete_Space_is_Countable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12672_33bb064463 : ∀ (S : Type*) [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace.SeparableSpace S], Countable S := by
  intro S _ _ hS
  exact (TopologicalSpace.separableSpace_iff_countable).mp hS
