module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Divisibility by 10\"", "url": "https://proofwiki.org/wiki/Divisibility_by_10"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-rpb596hx.lean"], "exit": 0}, "proof_sha256": "343ddac0453246094303469c7bc687ca2a764ea5e249139d7f9a107de9b2e882", "stored_at": "2026-11-24T16:01:11+00:00"}
-/

public section

/--
An [[Definition:Integer|integer]] $N$ expressed in [[Definition:Decimal Notation|decimal notation]] is [[Definition:Divisor of Integer|divisible]] by $10$ {{iff}} the [[Definition:Least Significant Digit|least significant digit]] of $N$ is $0$.
That is:
:$N = \sqbrk {a_n \ldots a_2 a_1 a_0}_{10} = a_0 + a_1 10 + a_2 10^2 + \cdots + a_n 10^n$ is [[Definition:Divisor of Integer|divisible]] by $10$
{{iff}}:
:$a_0 = 0$

Citation: {"source": "ProofWiki, \"Divisibility by 10\"", "url": "https://proofwiki.org/wiki/Divisibility_by_10", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13388_2478000db9 : ∀ (N : ℤ) (n : ℕ) (a : ℕ → ℕ), (∀ k, k ≤ n → a k < 10) → N = ∑ k ∈ Finset.range (n + 1), (a k : ℤ) * (10 : ℤ) ^ k → ((10 : ℤ) ∣ N ↔ a 0 = 0) := by
  intro N n a ha hN
  let f : ℕ → ℤ := fun k => (a k : ℤ) * (10 : ℤ) ^ k
  have hdvd : ∀ m, ((10 : ℤ) ∣ ∑ k ∈ Finset.range (m + 1), f k) ↔ a 0 = 0 := by
    intro m
    induction m with
    | zero =>
        simp only [Finset.sum_range_succ, Finset.sum_range_zero,
          f, pow_zero, mul_one, zero_add]
        constructor
        · intro hd
          rcases hd with ⟨z, hz⟩
          have hlt : (a 0 : ℤ) < 10 := by
            exact_mod_cast ha 0 (Nat.zero_le n)
          have hnonneg : 0 ≤ (a 0 : ℤ) := Int.natCast_nonneg _
          have hz0 : z = 0 := by omega
          have ha0 : (a 0 : ℤ) = 0 := by simpa [hz0] using hz
          exact_mod_cast ha0
        · intro h
          rw [h]
          exact dvd_zero (10 : ℤ)
    | succ m ih =>
        have hs :
            (∑ k ∈ Finset.range (Nat.succ m + 1), f k) =
              (∑ k ∈ Finset.range (m + 1), f k) + f (m + 1) := by
          simp only [Nat.succ_eq_add_one]
          rw [Finset.sum_range_succ]
        have ht : (10 : ℤ) ∣ f (m + 1) := by
          refine ⟨(a (m + 1) : ℤ) * (10 : ℤ) ^ m, ?_⟩
          dsimp [f]
          rw [pow_succ]
          ring
        rw [hs]
        constructor
        · intro h
          have hp : (10 : ℤ) ∣ ∑ k ∈ Finset.range (m + 1), f k := by
            rcases h with ⟨x, hx⟩
            rcases ht with ⟨y, hy⟩
            refine ⟨x - y, ?_⟩
            linear_combination hx - hy
          exact ih.mp hp
        · intro h
          rcases ih.mpr h with ⟨x, hx⟩
          rcases ht with ⟨y, hy⟩
          refine ⟨x + y, ?_⟩
          calc
            (∑ k ∈ Finset.range (m + 1), f k) + f (m + 1) =
                (10 : ℤ) * x + (10 : ℤ) * y := by rw [hx, hy]
            _ = (10 : ℤ) * (x + y) := by ring
  constructor
  · intro h
    have hs : (10 : ℤ) ∣ ∑ k ∈ Finset.range (n + 1), f k := by
      rw [← hN]
      exact h
    exact (hdvd n).mp hs
  · intro h
    rw [hN]
    exact (hdvd n).mpr h
