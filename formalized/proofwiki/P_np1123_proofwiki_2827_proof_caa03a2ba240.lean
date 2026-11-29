module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Second-Countable Space is Lindelöf\"", "url": "https://proofwiki.org/wiki/Second-Countable_Space_is_Lindelöf"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-g7rnsq_d.lean"], "exit": 0}, "proof_sha256": "caa03a2ba2404803cd4bc4dd649e968d10acf3a025c918d04b61487b1b73d9ee", "stored_at": "2026-11-24T13:00:32+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Topological Space|topological space]] which is [[Definition:Second-Countable Space|second-countable]].
Then $T$ is also a [[Definition:Lindelöf Space|Lindelöf space]].

Citation: {"source": "ProofWiki, \"Second-Countable Space is Lindelöf\"", "url": "https://proofwiki.org/wiki/Second-Countable_Space_is_Lindelöf", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2827_8eaaaa56ce : ∀ (T : Type*) [TopologicalSpace T] [SecondCountableTopology T], LindelofSpace T := by
  intro T; infer_instance
