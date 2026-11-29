module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set Difference with Set Difference\"", "url": "https://proofwiki.org/wiki/Set_Difference_with_Set_Difference"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ei7hhyp3.lean"], "exit": 0}, "proof_sha256": "f766b61af86ed710c74326e51d562ce0b06cc9e3fb03604eff2aeac8032c55b0", "stored_at": "2026-11-24T15:01:16+00:00"}
-/

public section

/--
:$S \setminus \paren {S \setminus T} = S \cap T = T \setminus \paren {T \setminus S}$

Citation: {"source": "ProofWiki, \"Set Difference with Set Difference\"", "url": "https://proofwiki.org/wiki/Set_Difference_with_Set_Difference", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_110_f55e529ba5 : ∀ {α : Type*} (S T : Set α), (S \ (S \ T) = S ∩ T) ∧ (S ∩ T = T \ (T \ S)) := by
  intros
  constructor <;> ext x <;> simp [and_comm]
