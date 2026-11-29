module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Countable Particular Point Space is Lindelöf\"", "url": "https://proofwiki.org/wiki/Countable_Particular_Point_Space_is_Lindelöf"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ngjcqg51.lean"], "exit": 0}, "proof_sha256": "e5f585d755be2fc604ce232afa4a0788485cb2549fe7475066b5e8b15aa05a3c", "stored_at": "2026-11-24T16:00:54+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau_p}$ be a [[Definition:Countable Particular Point Topology|countable particular point space]].
Then $T$ is a [[Definition:Lindelöf Space|Lindelöf apace]].

Citation: {"source": "ProofWiki, \"Countable Particular Point Space is Lindelöf\"", "url": "https://proofwiki.org/wiki/Countable_Particular_Point_Space_is_Lindelöf", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3118_d69dc71554 : ∀ (S : Type*) [TopologicalSpace S] [Countable S] (p : S),
    (∀ U : Set S, IsOpen U ↔ U = ∅ ∨ p ∈ U) → LindelofSpace S := by
  intro S _ _ p _; infer_instance
