module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set Difference of Complements\"", "url": "https://proofwiki.org/wiki/Set_Difference_of_Complements"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ku_bqzuo.lean"], "exit": 0}, "proof_sha256": "951fcf1354f164efd5c4489b37ab4087e33a5ae94739f5645f60d17f440a173e", "stored_at": "2026-11-24T14:00:31+00:00"}
-/

public section

/--
:$\complement \left({S}\right) \setminus \complement \left({T}\right) = T \setminus S$

Citation: {"source": "ProofWiki, \"Set Difference of Complements\"", "url": "https://proofwiki.org/wiki/Set_Difference_of_Complements", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_138_b83911b5df : ∀ {α : Type _} (S T : Set α), Sᶜ \ Tᶜ = T \ S := by intro α S T; ext x; simp [and_comm]
