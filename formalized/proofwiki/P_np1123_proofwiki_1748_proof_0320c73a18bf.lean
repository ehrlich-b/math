module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sum of Sequence of Odd Index Fibonacci Numbers\"", "url": "https://proofwiki.org/wiki/Sum_of_Sequence_of_Odd_Index_Fibonacci_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-sd_vbdge.lean"], "exit": 0}, "proof_sha256": "0320c73a18bf93002a8fb01a7dc480ef8257203497c472101273c59f434e5651", "stored_at": "2026-11-24T17:00:45+00:00"}
-/

public section

/--
{{begin-eqn}}
{{eqn | lo= \forall n \ge 1:
      | l = \sum_{j \mathop = 1}^n F_{2 j - 1}
      | r = F_1 + F_3 + F_5 + \cdots + F_{2 n - 1}
      | c =
}}
{{eqn | r = F_{2 n}
      | c =
}}
{{end-eqn}}

Citation: {"source": "ProofWiki, \"Sum of Sequence of Odd Index Fibonacci Numbers\"", "url": "https://proofwiki.org/wiki/Sum_of_Sequence_of_Odd_Index_Fibonacci_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1748_760b4a9d78 : ∀ n : ℕ, n ≥ 1 → (∑ j ∈ Finset.Icc 1 n, Nat.fib (2 * j - 1)) = Nat.fib (2 * n) := by
  intro n
  induction n with
  | zero =>
      intro h
      omega
  | succ n ih =>
      intro h
      have hsum : (∑ j ∈ Finset.Icc 1 n, Nat.fib (2 * j - 1)) = Nat.fib (2 * n) := by
        cases n with
        | zero => simp
        | succ k => exact ih (by omega)
      rw [Finset.sum_Icc_succ_top h, hsum]
      rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.fib_add_two]
