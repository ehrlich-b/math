module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Algebraically Closed Field is Perfect\"", "url": "https://proofwiki.org/wiki/Algebraically_Closed_Field_is_Perfect"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-sstjku5t.lean"], "exit": 0}, "proof_sha256": "47b45bcac4d5142995b6dcfc28d7e8bbff65cc0397e165dec2575711d048e97a", "stored_at": "2026-11-24T15:01:18+00:00"}
-/

public section

/--
Let $F$ be an [[Definition:Algebraically Closed Field|algebraically closed field]].
Then $F$ is [[Definition:Perfect Field|perfect]].

Citation: {"source": "ProofWiki, \"Algebraically Closed Field is Perfect\"", "url": "https://proofwiki.org/wiki/Algebraically_Closed_Field_is_Perfect", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13806_372535add1 : ∀ (F : Type*) [Field F] [IsAlgClosed F], PerfectField F := by
  intro F
  exact inferInstance
