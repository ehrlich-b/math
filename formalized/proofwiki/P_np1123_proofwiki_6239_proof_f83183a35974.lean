module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Two Ring is Boolean Ring\"", "url": "https://proofwiki.org/wiki/Two_Ring_is_Boolean_Ring"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-2d419j6_.lean"], "exit": 0}, "proof_sha256": "f83183a35974058567f213cdb450630dce242f65b68750257e8399237ced53fa", "stored_at": "2026-11-24T15:01:10+00:00"}
-/

public section

/--
Let $2$ be the [[Definition:Two Ring|two ring]].
Then $2$ is a [[Definition:Boolean Ring|Boolean ring]].

Citation: {"source": "ProofWiki, \"Two Ring is Boolean Ring\"", "url": "https://proofwiki.org/wiki/Two_Ring_is_Boolean_Ring", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6239_bf44d0e84c : Nonempty (BooleanRing (ZMod 2)) := by
  refine ⟨{ (inferInstance : Ring (ZMod 2)) with isIdempotentElem := fun a => ?_ }⟩
  fin_cases a <;> rfl
