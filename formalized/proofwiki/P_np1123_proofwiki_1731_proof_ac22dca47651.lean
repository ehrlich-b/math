module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Not All URM Computable Functions are Primitive Recursive\"", "url": "https://proofwiki.org/wiki/Not_All_URM_Computable_Functions_are_Primitive_Recursive"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7nw45772.lean"], "exit": 0}, "proof_sha256": "ac22dca47651e45fb61c1adbbf1af84ba99db5997894c3defc1035ef1d0f7a2c", "stored_at": "2026-11-24T17:00:45+00:00"}
-/

public section

/--
There exist [[Definition:URM Computability#Function|URM computable functions]] which are not [[Definition:Primitive Recursive Function|primitive recursive]].

Citation: {"source": "ProofWiki, \"Not All URM Computable Functions are Primitive Recursive\"", "url": "https://proofwiki.org/wiki/Not_All_URM_Computable_Functions_are_Primitive_Recursive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1731_2bdfd7ad4c : ∃ f : ℕ → ℕ, Computable f ∧ ¬ Primrec f := by
  exact ⟨fun n => ack n n, computable₂_ack.comp Computable.id Computable.id,
    not_primrec_ack_self⟩
