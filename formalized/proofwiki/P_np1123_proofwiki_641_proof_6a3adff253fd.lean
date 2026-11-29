module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence of Greatest Common Divisor\"", "url": "https://proofwiki.org/wiki/Existence_of_Greatest_Common_Divisor"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-r4851h_o.lean"], "exit": 0}, "proof_sha256": "6a3adff253fd24226d4e9fea578bc0ce6b2b728bd548be732a534846265052a2", "stored_at": "2026-11-24T16:00:56+00:00"}
-/

public section

/--
Let $a, b \in \Z$ be [[Definition:Integer|integers]] such that $a \ne 0$ or $b \ne 0$.
Then the [[Definition:Greatest Common Divisor of Integers|greatest common divisor]] of $a$ and $b$ exists.

Citation: {"source": "ProofWiki, \"Existence of Greatest Common Divisor\"", "url": "https://proofwiki.org/wiki/Existence_of_Greatest_Common_Divisor", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_641_249456245e : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → ∃ d : ℤ, 0 < d ∧ d ∣ a ∧ d ∣ b ∧ ∀ c : ℤ, c ∣ a → c ∣ b → c ∣ d := by
  intro a b hab
  refine ⟨(Int.gcd a b : ℕ), ?_, Int.gcd_dvd_left a b, Int.gcd_dvd_right a b, ?_⟩
  · rcases hab with ha | hb
    · exact_mod_cast Int.gcd_pos_of_ne_zero_left b ha
    · exact_mod_cast (by simpa [Int.gcd_comm] using Int.gcd_pos_of_ne_zero_left a hb)
  · intro c hca hcb; exact Int.dvd_coe_gcd hca hcb
