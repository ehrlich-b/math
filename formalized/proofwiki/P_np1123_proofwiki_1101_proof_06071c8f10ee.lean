module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Integers are Countably Infinite\"", "url": "https://proofwiki.org/wiki/Integers_are_Countably_Infinite"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o4q6mf0l.lean"], "exit": 0}, "proof_sha256": "06071c8f10ee5ca6e16e9a6ba374b67f673044ed26c48f80cd486f525cff0afb", "stored_at": "2026-11-24T17:00:42+00:00"}
-/

public section

/--
The [[Definition:Set|set]] $\Z$ of [[Definition:Integer|integers]] is [[Definition:Countably Infinite|countably infinite]].

Citation: {"source": "ProofWiki, \"Integers are Countably Infinite\"", "url": "https://proofwiki.org/wiki/Integers_are_Countably_Infinite", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1101_cc23715734 : Countable ℤ ∧ Infinite ℤ := by
  exact ⟨inferInstance, inferInstance⟩
