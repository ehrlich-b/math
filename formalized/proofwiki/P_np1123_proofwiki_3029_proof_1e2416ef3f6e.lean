module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Uncountable Discrete Space is not Lindelöf\"", "url": "https://proofwiki.org/wiki/Uncountable_Discrete_Space_is_not_Lindelöf"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-dxa6_58h.lean"], "exit": 0}, "proof_sha256": "1e2416ef3f6eeb7da31daf7ce34ee56dd18c909ec2602797da1a85eab23e1757", "stored_at": "2026-11-24T13:00:40+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be an [[Definition:Uncountable Discrete Topology|uncountable discrete topological space]].
Then $T$ is not a [[Definition:Lindelöf Space|Lindelöf space]].

Citation: {"source": "ProofWiki, \"Uncountable Discrete Space is not Lindelöf\"", "url": "https://proofwiki.org/wiki/Uncountable_Discrete_Space_is_not_Lindelöf", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3029_04c96320db : ∀ (S : Type*) [TopologicalSpace S] [DiscreteTopology S] [Uncountable S], ¬ LindelofSpace S := by
  intro S _ _ hunc hL
  exact hunc.not_countable countable_of_Lindelof_of_discrete
