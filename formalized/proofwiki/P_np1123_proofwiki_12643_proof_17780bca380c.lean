module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sum over k of Stirling Number of the Second Kind of n+1 with k+1 by Unsigned Stirling Number of the First Kind of k with m by -1^k-m\"", "url": "https://proofwiki.org/wiki/Sum_over_k_of_Stirling_Number_of_the_Second_Kind_of_n+1_with_k+1_by_Unsigned_Stirling_Number_of_the_First_Kind_of_k_with_m_by_-1^k-m"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6jo1ro9n.lean"], "exit": 0}, "proof_sha256": "17780bca380c8d65385f5b11452c6aa0804a5249283a72ba159e983c911876a8", "stored_at": "2026-11-24T12:00:42+00:00"}
-/

public section

/--
Let $m, n \in \Z_{\ge 0}$.
:$\displaystyle \sum_k \left\{ {n + 1 \atop k + 1}\right\} \left[{k \atop m}\right] \left({-1}\right)^{k - m} = \binom n m$
where:
:$\dbinom n m$ denotes a [[Definition:Binomial Coefficient|binomial coefficient]]
:$\displaystyle \left[{k \atop m}\right]$ denotes an [[Definition:Unsigned Stirling Numbers of the First Kind|unsigned Stirling number of the first kind]]
:$\displaystyle \left\{ {n + 1 \atop k + 1}\right\}$ denotes a [[Definition:Stirling Numbers of the Second Kind|Stirling number of the second kind]].

Citation: {"source": "ProofWiki, \"Sum over k of Stirling Number of the Second Kind of n+1 with k+1 by Unsigned Stirling Number of the First Kind of k with m by -1^k-m\"", "url": "https://proofwiki.org/wiki/Sum_over_k_of_Stirling_Number_of_the_Second_Kind_of_n+1_with_k+1_by_Unsigned_Stirling_Number_of_the_First_Kind_of_k_with_m_by_-1^k-m", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12643_4be007f394 : ∀ m n : ℕ,
    (∑ k ∈ Finset.range (n + 1),
      ((n + 1).stirlingSecond (k + 1) : ℤ) * (k.stirlingFirst m : ℤ) *
        (-1 : ℤ) ^ (k - m)) = (n.choose m : ℤ) := by
  intro m n
  let g : ℕ → ℕ → ℤ := fun m k =>
    (k.stirlingFirst m : ℤ) * (-1 : ℤ) ^ (k - m)
  let a : ℕ → ℕ → ℤ := fun n k =>
    (Nat.stirlingSecond (n + 1) (k + 1) : ℤ)
  let F : ℕ → ℕ → ℤ := fun n m =>
    ∑ k ∈ Finset.range (n + 1),
      (a n k * (k.stirlingFirst m : ℤ)) * (-1 : ℤ) ^ (k - m)
  have hterm (k m : ℕ) (hm : 0 < m) :
      (k + 1 : ℤ) * g m k + g m (k + 1) = g m k + g (m - 1) k := by
    dsimp [g]
    cases m with
    | zero => omega
    | succ q =>
      by_cases hk : k < q + 1
      · by_cases hsmall : k + 1 < q + 1
        · have hkq : k < q := by omega
          simp [Nat.stirlingFirst_eq_zero_of_lt hk,
            Nat.stirlingFirst_eq_zero_of_lt hsmall,
            Nat.stirlingFirst_eq_zero_of_lt hkq]
        · have heq : k = q := by omega
          subst k
          simp [Nat.stirlingFirst_self,
            Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self q)]
      · have hp : k - (q + 1) + 1 = k - q := by omega
        have hp' : k + 1 - (q + 1) = k - q := by omega
        rw [Nat.stirlingFirst_succ_succ, hp']
        simp only [Nat.add_succ_sub_one, Nat.add_zero]
        have hsign : (-1 : ℤ) ^ (k - q) = -(-1 : ℤ) ^ (k - (q + 1)) := by
          rw [← hp, pow_succ]
          norm_num
        rw [hsign]
        push_cast
        ring
  have hzero (r : ℕ) : F r 0 = 1 := by
    dsimp [F, a]
    rw [Finset.sum_eq_single 0]
    · simp [Nat.stirlingSecond_one_right]
    · intro k hk hne
      cases k with
      | zero => contradiction
      | succ k => simp
    · simp
  have hrec (r s : ℕ) (hs : 0 < s) : F (r + 1) s = F r s + F r (s - 1) := by
    have hexpand :
        (∑ k ∈ Finset.range (r + 1 + 1),
          ((Nat.stirlingSecond (r + 1 + 1) (k + 1) : ℤ) * (k.stirlingFirst s : ℤ)) *
            (-1 : ℤ) ^ (k - s)) =
        (∑ k ∈ Finset.range (r + 1 + 1),
          ((k + 1 : ℤ) * (Nat.stirlingSecond (r + 1) (k + 1) : ℤ) *
            (k.stirlingFirst s : ℤ)) * (-1 : ℤ) ^ (k - s)) +
        (∑ k ∈ Finset.range (r + 1 + 1),
          ((Nat.stirlingSecond (r + 1) k : ℤ) * (k.stirlingFirst s : ℤ)) *
            (-1 : ℤ) ^ (k - s)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Nat.stirlingSecond_succ_succ]
      push_cast
      ring
    have hA :
        (∑ k ∈ Finset.range (r + 1 + 1),
          ((k + 1 : ℤ) * (Nat.stirlingSecond (r + 1) (k + 1) : ℤ) *
            (k.stirlingFirst s : ℤ)) * (-1 : ℤ) ^ (k - s)) =
        ∑ k ∈ Finset.range (r + 1),
          ((k + 1 : ℤ) * (Nat.stirlingSecond (r + 1) (k + 1) : ℤ) *
            (k.stirlingFirst s : ℤ)) * (-1 : ℤ) ^ (k - s) := by
      rw [Finset.sum_range_succ]
      simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : r + 1 < r + 2)]
    have hB :
        (∑ k ∈ Finset.range (r + 1 + 1),
          ((Nat.stirlingSecond (r + 1) k : ℤ) * (k.stirlingFirst s : ℤ)) *
            (-1 : ℤ) ^ (k - s)) =
        ∑ k ∈ Finset.range (r + 1),
          ((Nat.stirlingSecond (r + 1) (k + 1) : ℤ) *
            ((k + 1).stirlingFirst s : ℤ)) * (-1 : ℤ) ^ (k + 1 - s) := by
      rw [Finset.sum_range_succ']
      simp [Nat.stirlingSecond_succ_zero]
    dsimp [F, a]
    calc
      (∑ k ∈ Finset.range (r + 1 + 1),
        ((Nat.stirlingSecond (r + 1 + 1) (k + 1) : ℤ) * (k.stirlingFirst s : ℤ)) *
          (-1 : ℤ) ^ (k - s)) = _ := hexpand
      _ = _ := by rw [hA, hB]
      _ = F r s + F r (s - 1) := by
        dsimp [F, a]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        have ht := hterm k s hs
        dsimp [g] at ht
        calc
          ((↑k + 1) * ↑((r + 1).stirlingSecond (k + 1)) * ↑(k.stirlingFirst s) *
              (-1 : ℤ) ^ (k - s) +
            ↑((r + 1).stirlingSecond (k + 1)) * ↑((k + 1).stirlingFirst s) *
              (-1 : ℤ) ^ (k + 1 - s)) =
              ↑((r + 1).stirlingSecond (k + 1)) *
                ((↑k + 1) * g s k + g s (k + 1)) := by
                  dsimp [g]
                  ring
          _ = ↑((r + 1).stirlingSecond (k + 1)) *
                (g s k + g (s - 1) k) := by rw [ht]
          _ = _ := by
                  dsimp [g]
                  ring
  change F n m = (n.choose m : ℤ)
  induction n generalizing m with
  | zero =>
      cases m <;> simp [F, a, Nat.stirlingSecond_one_right]
  | succ n ih =>
      cases m with
      | zero =>
          rw [hzero, Nat.choose_zero_right]
          norm_num
      | succ m =>
          rw [hrec n (m + 1) (by omega)]
          simp only [Nat.add_succ_sub_one, Nat.add_zero]
          rw [ih (m + 1), ih m, Nat.choose_succ_succ]
          push_cast
          ring
