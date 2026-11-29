module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Numbers whose Cyclic Permutations of 3-Digit Multiples are Multiples\"", "url": "https://proofwiki.org/wiki/Numbers_whose_Cyclic_Permutations_of_3-Digit_Multiples_are_Multiples"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-0xf18akz.lean"], "exit": 0}, "proof_sha256": "1f9d2fae37f47c0dd5bb69cc640484443dbd318d88df1b3eeee5c3533255dbcc", "stored_at": "2026-11-24T14:00:24+00:00"}
-/

public section

/--
Let $n$ be a two-[[Definition:Digit|digit]] [[Definition:Positive Integer|positive integer]] with the following property:
:Let $m$ be a $3$-[[Definition:Digit|digit]] [[Definition:Multiple of Integer|multiple]] of $n$.
:Then any [[Definition:Cyclic Permutation|cyclic permutation]] of the [[Definition:Digit|digits]] of $m$ is also a [[Definition:Multiple of Integer|multiple]] of $n$.
Then $n$ is either $27$ or $37$.

Citation: {"source": "ProofWiki, \"Numbers whose Cyclic Permutations of 3-Digit Multiples are Multiples\"", "url": "https://proofwiki.org/wiki/Numbers_whose_Cyclic_Permutations_of_3-Digit_Multiples_are_Multiples", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13721_a6addd69d1 : ∀ n : ℕ, 10 ≤ n → n < 100 → (∀ a b c : ℕ, 1 ≤ a → a < 10 → b < 10 → c < 10 → n ∣ (100 * a + 10 * b + c) → n ∣ (100 * b + 10 * c + a) ∧ n ∣ (100 * c + 10 * a + b)) → n = 27 ∨ n = 37 := by
  intro n hnlo hnhi h
  by_cases hsmall : n < 13
  · have hn : n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases hn with hn | hn | hn
    · subst n
      have hc := h 1 0 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hbad : ¬ (10 ∣ (1 : ℕ) ∧ 10 ∣ (10 : ℕ)) := by norm_num
      exact (hbad hc).elim
    · subst n
      have hc := h 1 1 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hbad : ¬ (11 ∣ (101 : ℕ) ∧ 11 ∣ (11 : ℕ)) := by norm_num
      exact False.elim (hbad hc)
    · subst n
      have hc := h 1 0 8 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have hbad : ¬ (12 ∣ (81 : ℕ) ∧ 12 ∣ (810 : ℕ)) := by norm_num
      exact False.elim (hbad hc)
  · have hn13 : 13 ≤ n := by omega
    let a := (8 * n) / 100
    let b := (8 * n) / 10 % 10
    let c := (8 * n) % 10
    have hdec : 100 * a + 10 * b + c = 8 * n := by
      dsimp [a, b, c]
      omega
    have ha : 1 ≤ a := by dsimp [a]; omega
    have ha' : a < 10 := by dsimp [a]; omega
    have hb : b < 10 := by dsimp [b]; omega
    have hc' : c < 10 := by dsimp [c]; omega
    have hperm := h a b c (by omega) ha' hb hc' (by
      rw [hdec]
      exact ⟨8, by omega⟩)
    dsimp [a, b, c] at hperm
    interval_cases n
    all_goals
      first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | norm_num at hperm
