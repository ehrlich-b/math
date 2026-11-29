module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cantor Space is Second-Countable\"", "url": "https://proofwiki.org/wiki/Cantor_Space_is_Second-Countable"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-etp0xqb2.lean"], "exit": 0}, "proof_sha256": "55610f944ab7067039e9e95b731a8133beb5b60edf3f6f7fa93539961a9a735b", "stored_at": "2026-11-24T16:01:13+00:00"}
-/

public section

/--
Let $T = \struct {\CC, \tau_d}$ be the [[Definition:Cantor Space|Cantor space]].
Then $T$ is a [[Definition:Second-Countable Space|second-countable space]].

Citation: {"source": "ProofWiki, \"Cantor Space is Second-Countable\"", "url": "https://proofwiki.org/wiki/Cantor_Space_is_Second-Countable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3937_794b9ba066 : SecondCountableTopology (ℕ → Bool) := by
  infer_instance
