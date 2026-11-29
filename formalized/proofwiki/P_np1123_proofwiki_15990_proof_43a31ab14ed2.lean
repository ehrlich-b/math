module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Golden Mean by One Minus Golden Mean equals Minus 1\"", "url": "https://proofwiki.org/wiki/Golden_Mean_by_One_Minus_Golden_Mean_equals_Minus_1"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8xdsijzx.lean"], "exit": 0}, "proof_sha256": "43a31ab14ed2a2782b6e478544fbe45feedb65eb55eedff3218d00d8cafdd213", "stored_at": "2026-11-24T15:00:59+00:00"}
-/

public section

/--
:$\phi \hat \phi = -1$
where:
:$\phi$ denotes the [[Definition:Golden Mean|golden mean]]
:$\hat \phi := 1 - \phi$

Citation: {"source": "ProofWiki, \"Golden Mean by One Minus Golden Mean equals Minus 1\"", "url": "https://proofwiki.org/wiki/Golden_Mean_by_One_Minus_Golden_Mean_equals_Minus_1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15990_706c721ef3 : ((1 + Real.sqrt 5) / 2 : ℝ) * (1 - (1 + Real.sqrt 5) / 2) = -1 := by
  nlinarith [Real.sq_sqrt (show 0 ≤ (5 : ℝ) by norm_num)]
