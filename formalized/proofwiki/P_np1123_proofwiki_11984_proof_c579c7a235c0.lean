module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closed Form for Pentagonal Numbers\"", "url": "https://proofwiki.org/wiki/Closed_Form_for_Pentagonal_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-kdlhlxxq.lean"], "exit": 0}, "proof_sha256": "c579c7a235c0773fa6c7578f709d8eb159ae6c18c161902cc21259f7fbb8559a", "stored_at": "2026-11-24T16:01:10+00:00"}
-/

public section

/--
The [[Definition:Closed-Form Expression|closed-form expression]] for the $n$th [[Definition:Pentagonal Number|pentagonal number]] is:
:$P_n = \dfrac {n \paren {3 n - 1} } 2$

Citation: {"source": "ProofWiki, \"Closed Form for Pentagonal Numbers\"", "url": "https://proofwiki.org/wiki/Closed_Form_for_Pentagonal_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11984_897ea9790c : ∀ n : ℕ, (∑ k ∈ Finset.range n, (3 * k + 1)) = n * (3 * n - 1) / 2 := by
  have hdouble : ∀ n : ℕ, 2 * (∑ k ∈ Finset.range n, (3 * k + 1)) = n * (3 * n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        rw [Nat.mul_add, ih]
        have hsub : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
        rw [hsub]
        by_cases hn : n = 0
        · subst n
          norm_num
        · have hcancel : 3 * n - 1 + 1 = 3 * n := by omega
          have hmul : n * (3 * n - 1) + n = n * (3 * n) := by
            calc
              n * (3 * n - 1) + n = n * (3 * n - 1) + n * 1 := by simp
              _ = n * ((3 * n - 1) + 1) := by rw [Nat.mul_add]
              _ = n * (3 * n) := by rw [hcancel]
          nlinarith
  intro n
  simp [← hdouble n]
