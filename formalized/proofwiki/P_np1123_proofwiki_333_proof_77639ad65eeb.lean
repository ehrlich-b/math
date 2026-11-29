module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Identity of Monoid is Cancellable\"", "url": "https://proofwiki.org/wiki/Identity_of_Monoid_is_Cancellable"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-1rgaw1u_.lean"], "exit": 0}, "proof_sha256": "77639ad65eeb2949ecea012dbd3b5b1a3a9bb6fa8adad72aa67551178fefcabe", "stored_at": "2026-11-24T13:00:27+00:00"}
-/

public section

/--
The [[Definition:Identity Element|identity]] of a [[Definition:Monoid|monoid]] is [[Definition:Cancellable Element|cancellable]].

Citation: {"source": "ProofWiki, \"Identity of Monoid is Cancellable\"", "url": "https://proofwiki.org/wiki/Identity_of_Monoid_is_Cancellable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_333_03bfe8d553 : ∀ (M : Type*) [Monoid M], Function.Injective (fun a : M => (1 : M) * a) ∧ Function.Injective (fun a : M => a * (1 : M)) := by intro M inst; constructor <;> intro a b h <;> simpa using h
