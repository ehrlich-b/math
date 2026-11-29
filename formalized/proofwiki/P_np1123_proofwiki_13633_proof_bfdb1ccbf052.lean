module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sequence of Dudeney Numbers\"", "url": "https://proofwiki.org/wiki/Sequence_of_Dudeney_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-xgfgfoo1.lean"], "exit": 0}, "proof_sha256": "bfdb1ccbf052cc344c8fd7235bb828f9465350c673d823d71238326ea9a2339e", "stored_at": "2026-11-24T15:01:18+00:00"}
-/

public section

/--
The only [[Definition:Dudeney Number|Dudeney numbers]] are:
:$0, 1, 8, 17, 18, 26, 27$
two of which are themselves [[Definition:Cube Number|cubes]], and one of which is [[Definition:Prime Number|prime]].

Citation: {"source": "ProofWiki, \"Sequence of Dudeney Numbers\"", "url": "https://proofwiki.org/wiki/Sequence_of_Dudeney_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13633_83e58b3162 : (∀ n : ℕ, (Nat.digits 10 (n ^ 3)).sum = n ↔ n = 0 ∨ n = 1 ∨ n = 8 ∨ n = 17 ∨ n = 18 ∨ n = 26 ∨ n = 27) ∧ (∀ n : ℕ, (n = 0 ∨ n = 1 ∨ n = 8 ∨ n = 17 ∨ n = 18 ∨ n = 26 ∨ n = 27) → ((∃ k : ℕ, 1 < k ∧ k ^ 3 = n) ↔ n = 8 ∨ n = 27)) ∧ (∀ n : ℕ, (n = 0 ∨ n = 1 ∨ n = 8 ∨ n = 17 ∨ n = 18 ∨ n = 26 ∨ n = 27) → (Nat.Prime n ↔ n = 17)) := by
  constructor
  · intro n
    constructor
    · intro hs
      by_cases hn : n = 0
      · exact Or.inl hn
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        let L := (Nat.digits 10 (n ^ 3)).length
        have hLpos : 0 < L := by
          dsimp [L]
          apply List.length_pos_iff.mpr
          apply Nat.digits_ne_nil_iff_ne_zero.mpr
          positivity
        have hsumle : (Nat.digits 10 (n ^ 3)).sum ≤ 9 * L := by
          dsimp [L]
          calc
            _ ≤ (Nat.digits 10 (n ^ 3)).length • 9 :=
              List.sum_le_length_nsmul _ _ (fun d hd => by
                have hd' := Nat.digits_lt_base (by norm_num : 1 < 10) hd
                omega)
            _ = 9 * (Nat.digits 10 (n ^ 3)).length := by simp [Nat.mul_comm]
        have hnle : n ≤ 9 * L := by simpa [hs] using hsumle
        have hpowLower : 10 ^ (L - 1) ≤ n ^ 3 := by
          apply (Nat.lt_digits_length_iff (by norm_num : 1 < 10) (n ^ 3)).mp
          dsimp [L]
          omega
        have growth : ∀ l : ℕ, 7 ≤ l → (9 * l) ^ 3 < 10 ^ (l - 1) := by
          intro l hl
          induction l with
          | zero => omega
          | succ l ih =>
            by_cases h7 : 7 ≤ l
            · have hi := ih h7
              have hmul : 9 * (l + 1) ≤ 2 * (9 * l) := by omega
              have hcube : (9 * (l + 1)) ^ 3 ≤ 8 * (9 * l) ^ 3 := by
                calc
                  _ ≤ (2 * (9 * l)) ^ 3 := Nat.pow_le_pow_left hmul 3
                  _ = 8 * (9 * l) ^ 3 := by ring
              have hexp : 8 * 10 ^ (l - 1) < 10 ^ l := by
                have hp : 0 < 10 ^ (l - 1) := by positivity
                have he : (l - 1) + 1 = l := Nat.sub_add_cancel (by omega)
                calc
                  8 * 10 ^ (l - 1) < 10 * 10 ^ (l - 1) :=
                    Nat.mul_lt_mul_of_pos_right (by norm_num) hp
                  _ = 10 ^ l := by
                    conv_rhs => rw [← he]
                    rw [pow_succ]
                    ring
              have hexp' : 10 ^ ((l + 1) - 1) = 10 ^ l := by congr 1
              rw [hexp']
              exact hcube.trans_lt (by nlinarith)
            · have : l = 6 := by omega
              subst l
              norm_num
        have hLle : L ≤ 6 := by
          by_contra hnot
          have hL7 : 7 ≤ L := by omega
          have hg := growth L hL7
          have hnCube : n ^ 3 ≤ (9 * L) ^ 3 := Nat.pow_le_pow_left hnle 3
          omega
        have hn54 : n ≤ 54 := by omega
        interval_cases n
        all_goals norm_num [Nat.digits, Nat.digitsAux] at hs
        all_goals norm_num [Nat.digits, Nat.digitsAux]
    · intro h
      rcases h with h | h | h | h | h | h | h
      · subst n
        norm_num [Nat.digits, Nat.digitsAux]
      · subst n
        norm_num [Nat.digits, Nat.digitsAux]
      · subst n
        norm_num [Nat.digits, Nat.digitsAux]
      · subst n
        norm_num [Nat.digits, Nat.digitsAux]
      · subst n
        norm_num [Nat.digits, Nat.digitsAux]
      · subst n
        norm_num [Nat.digits, Nat.digitsAux]
      · subst n
        norm_num [Nat.digits, Nat.digitsAux]
  · constructor
    · intro n hd
      constructor
      · rintro ⟨k, hk, hkn⟩
        have hk2 : 2 ≤ k := by omega
        have hcube : 8 ≤ k ^ 3 := by
          calc
            8 = 2 ^ 3 := by norm_num
            _ ≤ k ^ 3 := Nat.pow_le_pow_left hk2 3
        have hnotSmall : ∀ m : ℕ, m < 27 → m ≠ 8 → k ^ 3 ≠ m := by
          intro m hm hm8 heq
          by_cases hk3 : 3 ≤ k
          · have hcube27 : 27 ≤ k ^ 3 := by
              calc
                27 = 3 ^ 3 := by norm_num
                _ ≤ k ^ 3 := Nat.pow_le_pow_left hk3 3
            omega
          · have hk2' : k = 2 := by omega
            have heq8 : 8 = m := by simpa [hk2'] using heq
            omega
        rcases hd with h0 | h1 | h8 | h17 | h18 | h26 | h27
        · omega
        · omega
        · exact Or.inl h8
        · have hkn17 : k ^ 3 = 17 := by
            calc
              k ^ 3 = n := hkn
              _ = 17 := h17
          exact (hnotSmall 17 (by norm_num) (by norm_num) hkn17).elim
        · have hkn18 : k ^ 3 = 18 := by
            calc
              k ^ 3 = n := hkn
              _ = 18 := h18
          exact (hnotSmall 18 (by norm_num) (by norm_num) hkn18).elim
        · have hkn26 : k ^ 3 = 26 := by
            calc
              k ^ 3 = n := hkn
              _ = 26 := h26
          exact (hnotSmall 26 (by norm_num) (by norm_num) hkn26).elim
        · exact Or.inr h27
      · intro h
        rcases h with h | h
        · subst n
          exact ⟨2, by norm_num, by norm_num⟩
        · subst n
          exact ⟨3, by norm_num, by norm_num⟩
    · intro n hd
      constructor
      · intro hp
        rcases hd with h0 | h1 | h8 | h17 | h18 | h26 | h27
        · subst n
          norm_num at hp
        · subst n
          norm_num at hp
        · subst n
          norm_num at hp
        · exact h17
        · subst n
          norm_num at hp
        · subst n
          norm_num at hp
        · subst n
          norm_num at hp
      · intro h
        subst n
        norm_num
