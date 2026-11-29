module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Non-Zero Integers are Cancellable for Multiplication\"", "url": "https://proofwiki.org/wiki/Non-Zero_Integers_are_Cancellable_for_Multiplication"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-nuogtunf.lean"], "exit": 0}, "proof_sha256": "b94d2c7aea4c347d93d3a65adc02dece8d0abcfae1e79c0c512c5762411955f7", "stored_at": "2026-11-24T16:01:06+00:00"}
-/

public section

/--
Every non-zero [[Definition:Integer|integer]] is [[Definition:Cancellable Element|cancellable]] for [[Definition:Integer Multiplication|multiplication]].
That is:
:$\forall x, y, z \in \Z, x \ne 0: x y = x z \iff y = z$

Citation: {"source": "ProofWiki, \"Non-Zero Integers are Cancellable for Multiplication\"", "url": "https://proofwiki.org/wiki/Non-Zero_Integers_are_Cancellable_for_Multiplication", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_612_d10d6610bb : ∀ x y z : ℤ, x ≠ 0 → (x * y = x * z ↔ y = z) := by
  intro x y z hx
  exact ⟨mul_left_cancel₀ hx, fun h => congrArg (x * ·) h⟩
