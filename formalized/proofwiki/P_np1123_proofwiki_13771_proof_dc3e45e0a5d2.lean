module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Prime-Generating Quadratics of form 2 a squared plus p/29\"", "url": "https://proofwiki.org/wiki/Prime-Generating_Quadratics_of_form_2_a_squared_plus_p/29"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-tayouod1.lean"], "exit": 0}, "proof_sha256": "dc3e45e0a5d2c365e749522eada144ddc9ec011d3010b8a29cc1fc744c69279c", "stored_at": "2026-11-24T15:00:55+00:00"}
-/

public section

/--
The quadratic form:
:$2 a^2 + 29$
yields [[Definition:Prime Number|prime numbers]] for $a = 0, 1, \ldots, 28$.

Citation: {"source": "ProofWiki, \"Prime-Generating Quadratics of form 2 a squared plus p/29\"", "url": "https://proofwiki.org/wiki/Prime-Generating_Quadratics_of_form_2_a_squared_plus_p/29", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13771_bc5f205f6a : ∀ a : ℕ, a < 29 → 2 ≤ 2 * a ^ 2 + 29 ∧ ∀ m : ℕ, m ∣ 2 * a ^ 2 + 29 → m = 1 ∨ m = 2 * a ^ 2 + 29 := by
  intro a ha
  interval_cases a <;> exact Nat.prime_def.mp (by norm_num)
