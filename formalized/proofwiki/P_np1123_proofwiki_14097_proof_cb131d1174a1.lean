module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Numbers with 6 or more Prime Factors\"", "url": "https://proofwiki.org/wiki/Numbers_with_6_or_more_Prime_Factors"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-lpxfe36t.lean"], "exit": 0}, "proof_sha256": "cb131d1174a184615a6870833defb5d9baf5d570cc28f69c6212975bc3687b73", "stored_at": "2026-11-24T17:00:43+00:00"}
-/

public section

/--
The [[Definition:Integer Sequence|sequence]] of [[Definition:Positive Integer|positive integers]] with $6$ or more [[Definition:Prime Factor|prime factors]] (not necessarily [[Definition:Distinct|distinct]]) begins:
:$64, 96, 128, 144, 160, 192, 216, 224, 240, 256, \ldots$
{{OEIS|A046305}}

Citation: {"source": "ProofWiki, \"Numbers with 6 or more Prime Factors\"", "url": "https://proofwiki.org/wiki/Numbers_with_6_or_more_Prime_Factors", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14097_629fb079fb : ∀ n : ℕ, 0 < n → n ≤ 256 → (6 ≤ (Nat.primeFactorsList n).length ↔ n = 64 ∨ n = 96 ∨ n = 128 ∨ n = 144 ∨ n = 160 ∨ n = 192 ∨ n = 216 ∨ n = 224 ∨ n = 240 ∨ n = 256) := by
  intro n hn hbound
  interval_cases n <;> norm_num [Nat.primeFactorsList] at *
