module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rational Number Space is Completely Normal\"", "url": "https://proofwiki.org/wiki/Rational_Number_Space_is_Completely_Normal"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-_wbxojm5.lean"], "exit": 0}, "proof_sha256": "bc78d053a574c05bd4a45ae434b3f94278f50b78d6a1f0e474d93716fe30e6d3", "stored_at": "2026-11-24T13:00:29+00:00"}
-/

public section

/--
Let $\struct {\Q, \tau_d}$ be the [[Definition:Rational Number Space|rational number space]] under the [[Definition:Euclidean Topology on Real Number Line|Euclidean topology]] $\tau_d$.
Then $\struct {\Q, \tau_d}$ is a [[Definition:Completely Normal Space|completely normal space]].

Citation: {"source": "ProofWiki, \"Rational Number Space is Completely Normal\"", "url": "https://proofwiki.org/wiki/Rational_Number_Space_is_Completely_Normal", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8575_bd2ef4ae9d : CompletelyNormalSpace ℚ := by
  infer_instance
