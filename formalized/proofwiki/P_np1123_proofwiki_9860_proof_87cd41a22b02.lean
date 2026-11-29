module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Power of x by Exponential of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Power_of_x_by_Exponential_of_a_x"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-pax35c2w.lean"], "exit": 0}, "proof_sha256": "87cd41a22b02bd6c8db7f2a8b9be7d4299893de495c69d453788b785418af051", "stored_at": "2026-11-24T14:00:34+00:00"}
-/

public section

/--
Let $n$ be a [[Definition:Positive Integer|positive integer]].
Let $a$ be a non-zero [[Definition:Real Number|real number]].
Then:
{{begin-eqn}}
{{eqn | l = \int x^n e^{a x} \rd x
      | r = \frac {e^{a x} } a \paren {x^n - \dfrac {n x^{n - 1} } a + \dfrac {n \paren {n - 1} x^{n - 2} } {a^2} - \dfrac {n \paren {n - 1} \paren {n - 2} x^{n - 3} } {a^3} + \cdots + \dfrac {\paren {-1}^n n!} {a^n} } + C
      | c =
}}
{{eqn | r = \frac {e^{a x} } a \sum_{k \mathop = 0}^n \paren {\paren {-1}^k \frac {n^{\underline k} x^{n - k} } {a^k} } + C
      | c =
}}
{{end-eqn}}
where $n^{\underline k}$ denotes the $k$th [[Definition:Falling Factorial|falling factorial power]] of $n$.

Citation: {"source": "ProofWiki, \"Primitive of Power of x by Exponential of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Power_of_x_by_Exponential_of_a_x", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9860_2043063272 : ∀ (n : ℕ), 0 < n → ∀ (a : ℝ), a ≠ 0 → ∀ (C x : ℝ),
  HasDerivAt
    (fun y : ℝ =>
      (Real.exp (a * y) / a) *
        (∑ k ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ k * (∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ)) *
            y ^ (n - k) / a ^ k)) + C)
    (x ^ n * Real.exp (a * x)) x := by
  intro n hn a ha C x
  let P : ℕ → ℝ → ℝ := fun m y =>
    ∑ k ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ k * (∏ i ∈ Finset.range k, ((m - i : ℕ) : ℝ)) *
        y ^ (m - k) / a ^ k)
  let G : ℕ → ℝ → ℝ := fun m y => Real.exp (a * y) / a * P m y
  have hprod (m k : ℕ) :
      (∏ i ∈ Finset.range (k + 1), (((m + 1) - i : ℕ) : ℝ)) =
        (m + 1 : ℝ) * ∏ i ∈ Finset.range k, ((m - i : ℕ) : ℝ) := by
    rw [Finset.prod_range_succ']
    simp [Nat.succ_sub_succ_eq_sub]
    ring
  have hterm (m k : ℕ) (y : ℝ) :
      ((-1 : ℝ) ^ (k + 1) *
          (∏ i ∈ Finset.range (k + 1), (((m + 1) - i : ℕ) : ℝ)) *
          y ^ ((m + 1) - (k + 1)) / a ^ (k + 1)) =
        -((m + 1 : ℝ) / a) *
          ((-1 : ℝ) ^ k * (∏ i ∈ Finset.range k, ((m - i : ℕ) : ℝ)) *
            y ^ (m - k) / a ^ k) := by
    rw [hprod]
    simp only [Nat.succ_sub_succ_eq_sub, pow_succ]
    ring
  have hP (m : ℕ) (y : ℝ) :
      P (m + 1) y = y ^ (m + 1) - ((m + 1 : ℝ) / a) * P m y := by
    dsimp [P]
    rw [Finset.sum_range_succ']
    have hzero :
        (-1 : ℝ) ^ 0 * (∏ i ∈ Finset.range 0, (((m + 1) - i : ℕ) : ℝ)) *
          y ^ ((m + 1) - 0) / a ^ 0 = y ^ (m + 1) := by
      simp
    rw [hzero, add_comm]
    calc
      y ^ (m + 1) +
          (∑ k ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ (k + 1) *
              (∏ i ∈ Finset.range (k + 1), (((m + 1) - i : ℕ) : ℝ)) *
              y ^ ((m + 1) - (k + 1)) / a ^ (k + 1))) =
          y ^ (m + 1) +
            ∑ k ∈ Finset.range (m + 1),
              (-((m + 1 : ℝ) / a) *
                ((-1 : ℝ) ^ k * (∏ i ∈ Finset.range k, ((m - i : ℕ) : ℝ)) *
                  y ^ (m - k) / a ^ k)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        exact hterm m k y
      _ = y ^ (m + 1) - ((m + 1 : ℝ) / a) * P m y := by
        dsimp [P]
        rw [← Finset.mul_sum]
        ring
  have hE : HasDerivAt (fun y : ℝ => Real.exp (a * y) / a)
      (Real.exp (a * x)) x := by
    have hlin : HasDerivAt (fun y : ℝ => a * y) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (a * y))
        (Real.exp (a * x) * a) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (a * x)).comp x hlin
    convert hexp.div_const a using 1; field_simp [ha]
  have hG : ∀ m : ℕ, HasDerivAt (G m) (x ^ m * Real.exp (a * x)) x := by
    intro m
    induction m with
    | zero =>
        simpa [G, P] using hE
    | succ m ih =>
        have hrec (y : ℝ) :
            G (m + 1) y = Real.exp (a * y) / a * y ^ (m + 1) -
              ((m + 1 : ℝ) / a) * G m y := by
          simp only [G]
          rw [hP]
          ring
        have hpow : HasDerivAt (fun y : ℝ => y ^ (m + 1))
            ((m + 1 : ℝ) * x ^ m) x := by
          have hp := (hasDerivAt_id x).pow (m + 1)
          convert hp using 1
          · rfl
          · simp
        have hfirst := hE.mul hpow
        have hsecond := ih.const_mul ((m + 1 : ℝ) / a)
        have hderiv := hfirst.sub hsecond
        rw [show G (m + 1) =
            (fun y : ℝ => Real.exp (a * y) / a * y ^ (m + 1) -
              ((m + 1 : ℝ) / a) * G m y) from funext hrec]
        convert hderiv using 1; field_simp [ha]; ring
  simpa [G, P] using (hG n).add_const C
