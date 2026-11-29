module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Residue of Fibonacci Number Modulo Fibonacci Number/Lemma\"", "url": "https://proofwiki.org/wiki/Residue_of_Fibonacci_Number_Modulo_Fibonacci_Number/Lemma"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-qjq4_a19.lean"], "exit": 0}, "proof_sha256": "fbfd951f564db96e202ea31aca969edeca9c88cb2a3a02ae40bf59287cfc27af", "stored_at": "2026-11-24T14:00:25+00:00"}
-/

public section

/--
:$F_{m n + 1} \equiv \paren {\begin{cases} F_1 & : m \bmod 4 = 0 \\
F_{n - 1} & : m \bmod 4 = 1 \\
\paren {-1}^n F_1 & : m \bmod 4 = 2 \\
\paren {-1}^n F_{n - 1} & : m \bmod 4 = 3 \end{cases} } \pmod {F_n}$

Citation: {"source": "ProofWiki, \"Residue of Fibonacci Number Modulo Fibonacci Number/Lemma\"", "url": "https://proofwiki.org/wiki/Residue_of_Fibonacci_Number_Modulo_Fibonacci_Number/Lemma", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18843_4b11aef0c6 : ∀ m n : ℕ, 0 < n →
    Int.ModEq (Nat.fib n : ℤ) (Nat.fib (m * n + 1) : ℤ)
      (if m % 4 = 0 then (Nat.fib 1 : ℤ)
       else if m % 4 = 1 then (Nat.fib (n - 1) : ℤ)
       else if m % 4 = 2 then (-1 : ℤ) ^ n * (Nat.fib 1 : ℤ)
       else (-1 : ℤ) ^ n * (Nat.fib (n - 1) : ℤ)) := by
  intro m n hn
  let a : ℤ := (Nat.fib n : ℤ)
  let b : ℤ := (Nat.fib (n + 1) : ℤ)
  let c : ℤ := (Nat.fib (n - 1) : ℤ)
  have cassini : ∀ k : ℕ,
      (Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ) = (-1 : ℤ) ^ k := by
    intro k
    induction k with
    | zero => norm_num [Nat.fib_add_two]
    | succ k ih =>
      have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := by
        simpa using (Nat.fib_add_two (n := k))
      have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
        simpa using (Nat.fib_add_two (n := k + 1))
      rw [h2] at ⊢
      rw [h1] at ih ⊢
      have hsign : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by
        rw [pow_succ]
        ring
      rw [hsign]
      push_cast at ih ⊢
      nlinarith [ih]
  have hrecn : b = c + a := by
    dsimp [a, b, c]
    norm_cast
    exact Nat.fib_add_one (Nat.ne_of_gt hn)
  have hazero : Int.ModEq a a 0 :=
    Int.modEq_zero_iff_dvd.mpr (dvd_refl a)
  have hbc : Int.ModEq a b c := by
    rw [hrecn]
    exact hazero.add_left c
  have hsqeq : b ^ 2 = a * (Nat.fib (n + 2) : ℤ) + (-1 : ℤ) ^ n := by
    dsimp [a, b]
    have h := cassini n
    linarith
  have hsq : Int.ModEq a (b ^ 2) ((-1 : ℤ) ^ n) := by
    rw [hsqeq]
    have hz : Int.ModEq a (a * (Nat.fib (n + 2) : ℤ)) 0 :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_right a _)
    simpa only [zero_add] using hz.add_right ((-1 : ℤ) ^ n)
  have hs2 : ((-1 : ℤ) ^ n) ^ 2 = 1 := by
    rw [pow_two, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hfour : Int.ModEq a (b ^ 4) 1 := by
    simpa [← pow_mul, hs2] using hsq.pow 2
  have hrec (k : ℕ) :
      (Nat.fib ((k + 1) * n + 1) : ℤ) =
        a * (Nat.fib (k * n) : ℤ) + b * (Nat.fib (k * n + 1) : ℤ) := by
    have hidx : (k + 1) * n + 1 = n + k * n + 1 := by ring
    rw [hidx, Nat.fib_add]
    simp [a, b]
  have hseq : ∀ k : ℕ,
      Int.ModEq a (Nat.fib (k * n + 1) : ℤ) (b ^ k) := by
    intro k
    induction k with
    | zero => simp [a, b]
    | succ k ih =>
      rw [hrec k]
      have hz : Int.ModEq a (a * (Nat.fib (k * n) : ℤ)) 0 :=
        Int.modEq_zero_iff_dvd.mpr (dvd_mul_right a _)
      simpa [pow_succ, mul_comm] using hz.add (ih.mul_left b)
  have hmdecomp : m % 4 + 4 * (m / 4) = m := by omega
  have hreduce : Int.ModEq a (b ^ m) (b ^ (m % 4)) := by
    rw [← hmdecomp, pow_add, pow_mul]
    simpa using (hfour.pow (m / 4)).mul_left (b ^ (m % 4))
  have hfinal : Int.ModEq a (b ^ (m % 4))
      (if m % 4 = 0 then (Nat.fib 1 : ℤ)
       else if m % 4 = 1 then (Nat.fib (n - 1) : ℤ)
       else if m % 4 = 2 then (-1 : ℤ) ^ n * (Nat.fib 1 : ℤ)
       else (-1 : ℤ) ^ n * (Nat.fib (n - 1) : ℤ)) := by
    by_cases h0 : m % 4 = 0
    · simp [h0]
    · by_cases h1 : m % 4 = 1
      · simpa [h0, h1] using hbc
      · by_cases h2 : m % 4 = 2
        · simpa [h0, h1, h2] using hsq
        · have h3 : m % 4 = 3 := by omega
          simpa [h0, h1, h2, h3, pow_succ] using hsq.mul hbc
  simpa [a, b, c] using (hseq m).trans (hreduce.trans hfinal)
