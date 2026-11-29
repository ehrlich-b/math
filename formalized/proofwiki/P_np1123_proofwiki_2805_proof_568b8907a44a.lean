module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Perfectly Normal Space is Completely Normal Space\"", "url": "https://proofwiki.org/wiki/Perfectly_Normal_Space_is_Completely_Normal_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6tmoyf2l.lean"], "exit": 0}, "proof_sha256": "568b8907a44acbe9a2b3e7e8871661a6f37402f04916ef90fd9be38c2de9d7ff", "stored_at": "2026-11-24T12:00:35+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Perfectly Normal Space|perfectly normal space]].
Then $T$ is also a [[Definition:Completely Normal Space|completely normal space]].

Citation: {"source": "ProofWiki, \"Perfectly Normal Space is Completely Normal Space\"", "url": "https://proofwiki.org/wiki/Perfectly_Normal_Space_is_Completely_Normal_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2805_3ae02e93a4 : ∀ (S : Type*) [TopologicalSpace S]
    [PerfectlyNormalSpace S], CompletelyNormalSpace S := by
  intro
  infer_instance
