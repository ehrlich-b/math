module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"First Inversion Formula for Stirling Numbers\"", "url": "https://proofwiki.org/wiki/First_Inversion_Formula_for_Stirling_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8lxbrv3m.lean"], "exit": 0}, "proof_sha256": "50ec0ffcb14c2b2369e1a951f43dc00b2b74805f353a028cfa789c7484c24a88", "stored_at": "2026-11-24T14:00:23+00:00"}
-/

public section

/--
For all $m, n \in \Z_{\ge 0}$:
:$\displaystyle \sum_k \left[{n \atop k}\right] \left\{ {k \atop m}\right\} \left({-1}\right)^{n - k} = \delta_{m n}$
where:
:$\displaystyle \left[{n \atop k}\right]$ denotes an [[Definition:Unsigned Stirling Numbers of the First Kind|unsigned Stirling number of the first kind]]
:$\displaystyle \left\{ {k \atop m}\right\}$ denotes a [[Definition:Stirling Numbers of the Second Kind|Stirling number of the second kind]]
:$\delta_{m n}$ denotes the [[Definition:Kronecker Delta|Kronecker delta]].

Citation: {"source": "ProofWiki, \"First Inversion Formula for Stirling Numbers\"", "url": "https://proofwiki.org/wiki/First_Inversion_Formula_for_Stirling_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12587_8b20d43fee : ∀ m n : ℕ,
  (∑ k ∈ Finset.range (n + 1),
    (Nat.stirlingFirst n k : ℤ) * (Nat.stirlingSecond k m : ℤ) *
      (-1 : ℤ) ^ (n - k)) = (if m = n then 1 else 0) := by
  let a : ℕ → ℕ → ℤ := fun n k =>
    (-1 : ℤ) ^ n * (Nat.stirlingFirst n k : ℤ) * (-1 : ℤ) ^ k
  let F : ℕ → ℕ → ℤ := fun n m =>
    ∑ k ∈ Finset.range (n + 1), a n k * (Nat.stirlingSecond k m : ℤ)
  have ha (n k : ℕ) : a (n + 1) (k + 1) = a n k - (n : ℤ) * a n (k + 1) := by
    simp only [a, Nat.stirlingFirst_succ_succ, pow_succ]
    push_cast
    ring
  have ha0 (n : ℕ) : (n : ℤ) * a n 0 = 0 := by
    cases n <;> simp [a, Nat.stirlingFirst_succ_zero]
  have hatop (n : ℕ) : a n (n + 1) = 0 := by
    simp [a, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n)]
  have hshift (n m : ℕ) :
      (n : ℤ) * (∑ j ∈ Finset.range (n + 1),
        a n (j + 1) * (Nat.stirlingSecond (j + 1) m : ℤ)) = (n : ℤ) * F n m := by
    let g : ℕ → ℤ := fun j => a n j * (Nat.stirlingSecond j m : ℤ)
    have hs : (∑ j ∈ Finset.range (n + 1), g (j + 1)) =
        (∑ j ∈ Finset.range (n + 1), g j) + g (n + 1) - g 0 := by
      have h1 := Finset.sum_range_succ' g (n + 1)
      have h2 := Finset.sum_range_succ g (n + 1)
      rw [h1] at h2
      linarith
    have htop : g (n + 1) = 0 := by
      simp [g, hatop]
    have hzero : (n : ℤ) * g 0 = 0 := by
      dsimp [g]
      calc
        (n : ℤ) * ((a n 0) * (Nat.stirlingSecond 0 m : ℤ)) =
            ((n : ℤ) * a n 0) * (Nat.stirlingSecond 0 m : ℤ) := by ring
        _ = 0 := by rw [ha0]; simp
    change (n : ℤ) * (∑ j ∈ Finset.range (n + 1), g (j + 1)) =
      (n : ℤ) * (∑ j ∈ Finset.range (n + 1), g j)
    rw [hs, htop]
    calc
      (n : ℤ) * ((∑ j ∈ Finset.range (n + 1), g j) + 0 - g 0) =
          (n : ℤ) * (∑ j ∈ Finset.range (n + 1), g j) - (n : ℤ) * g 0 := by ring
      _ = (n : ℤ) * (∑ j ∈ Finset.range (n + 1), g j) := by rw [hzero]; ring
  have hzero (n : ℕ) : F (n + 1) 0 = 0 := by
    unfold F
    rw [Finset.sum_range_succ' (fun k => a (n + 1) k *
      (Nat.stirlingSecond k 0 : ℤ)) (n + 1)]
    simp [a, Nat.stirlingFirst_succ_zero]
  have hsucc (n m : ℕ) :
      F (n + 1) (m + 1) = (((m + 1 : ℕ) : ℤ) - (n : ℤ)) * F n (m + 1) + F n m := by
    have hexpand : F (n + 1) (m + 1) =
        (∑ j ∈ Finset.range (n + 1), a n j *
          (Nat.stirlingSecond (j + 1) (m + 1) : ℤ)) -
        (n : ℤ) * (∑ j ∈ Finset.range (n + 1), a n (j + 1) *
          (Nat.stirlingSecond (j + 1) (m + 1) : ℤ)) := by
      unfold F
      rw [Finset.sum_range_succ' (fun k => a (n + 1) k *
        (Nat.stirlingSecond k (m + 1) : ℤ)) (n + 1)]
      have hb : a (n + 1) 0 * (Nat.stirlingSecond 0 (m + 1) : ℤ) = 0 := by
        simp [a, Nat.stirlingFirst_succ_zero]
      rw [hb, add_zero]
      calc
        (∑ j ∈ Finset.range (n + 1),
            a (n + 1) (j + 1) * (Nat.stirlingSecond (j + 1) (m + 1) : ℤ)) =
            ∑ j ∈ Finset.range (n + 1),
              (a n j - (n : ℤ) * a n (j + 1)) *
                (Nat.stirlingSecond (j + 1) (m + 1) : ℤ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [ha]
        _ = (∑ j ∈ Finset.range (n + 1), a n j *
              (Nat.stirlingSecond (j + 1) (m + 1) : ℤ)) -
            (n : ℤ) * (∑ j ∈ Finset.range (n + 1), a n (j + 1) *
              (Nat.stirlingSecond (j + 1) (m + 1) : ℤ)) := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    have hfirst : (∑ j ∈ Finset.range (n + 1), a n j *
          (Nat.stirlingSecond (j + 1) (m + 1) : ℤ)) =
        ((m + 1 : ℕ) : ℤ) * F n (m + 1) + F n m := by
      unfold F
      calc
        (∑ j ∈ Finset.range (n + 1), a n j *
            (Nat.stirlingSecond (j + 1) (m + 1) : ℤ)) =
            ∑ j ∈ Finset.range (n + 1),
              (((m + 1 : ℕ) : ℤ) * (a n j * (Nat.stirlingSecond j (m + 1) : ℤ)) +
                a n j * (Nat.stirlingSecond j m : ℤ)) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Nat.stirlingSecond_succ_succ]
          push_cast
          ring
        _ = ((m + 1 : ℕ) : ℤ) *
              (∑ j ∈ Finset.range (n + 1), a n j * (Nat.stirlingSecond j (m + 1) : ℤ)) +
            ∑ j ∈ Finset.range (n + 1), a n j * (Nat.stirlingSecond j m : ℤ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hexpand, hfirst, hshift]
    ring
  have hmain : ∀ n m : ℕ, F n m = (if m = n then 1 else 0) := by
    intro n
    induction n with
    | zero =>
        intro m
        cases m with
        | zero => simp [F, a]
        | succ m => simp [F, a]
    | succ n ih =>
        intro m
        cases m with
        | zero =>
            rw [hzero]
            simp
        | succ m =>
            rw [hsucc]
            by_cases hm : m = n
            · subst m
              simp [ih]
            · by_cases hs : m + 1 = n
              · subst n
                simp [ih]
              · simp [ih, hm, hs]
  have hsign (n k : ℕ) (hk : k ≤ n) :
      (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by
    have hp : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k := by
      calc
        (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - k + k) := by congr 1; omega
        _ = (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k := by rw [pow_add]
    have hs : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ (n - k) *
          ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by rw [hs, mul_one]
      _ = ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
      _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ k := by rw [← hp]
  have hconvert (n k : ℕ) (hk : k ≤ n) :
      (Nat.stirlingFirst n k : ℤ) * (-1 : ℤ) ^ (n - k) = a n k := by
    rw [hsign n k hk]
    simp [a]
    ring
  intro m n
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingFirst n k : ℤ) * (Nat.stirlingSecond k m : ℤ) *
          (-1 : ℤ) ^ (n - k)) = F n m := by
    unfold F
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    calc
      (Nat.stirlingFirst n k : ℤ) * (Nat.stirlingSecond k m : ℤ) *
          (-1 : ℤ) ^ (n - k) =
          ((Nat.stirlingFirst n k : ℤ) * (-1 : ℤ) ^ (n - k)) *
            (Nat.stirlingSecond k m : ℤ) := by ring
      _ = a n k * (Nat.stirlingSecond k m : ℤ) := by rw [hconvert n k hk']
  rw [hsum, hmain]
