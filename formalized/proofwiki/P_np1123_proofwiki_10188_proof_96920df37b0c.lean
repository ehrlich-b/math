module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"First Element of Geometric Sequence that divides Last also divides Second\"", "url": "https://proofwiki.org/wiki/First_Element_of_Geometric_Sequence_that_divides_Last_also_divides_Second"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8r0txqdr.lean"], "exit": 0}, "proof_sha256": "96920df37b0c1a8c26c30521a55ca8bb74dc17611831a7dda8478a796285e913", "stored_at": "2026-11-24T12:00:41+00:00"}
-/

public section

/--
Let $P = \sequence {a_j}_{0 \mathop \le j \mathop \le n}$ be a [[Definition:Geometric Sequence of Integers|geometric sequence of integers]] of [[Definition:Length of Sequence|length]] $n$.
Let $a_0$ be a [[Definition:Divisor of Integer|divisor]] of $a_n$.
Then $a_0$ is a [[Definition:Divisor of Integer|divisor]] of $a_2$.
{{:Euclid:Proposition/VIII/7}}

Citation: {"source": "ProofWiki, \"First Element of Geometric Sequence that divides Last also divides Second\"", "url": "https://proofwiki.org/wiki/First_Element_of_Geometric_Sequence_that_divides_Last_also_divides_Second", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10188_b44ff4e898 : ∀ (n : ℕ) (a : ℕ → ℤ), 2 ≤ n → (∃ r : ℚ, ∀ j ≤ n, (a j : ℚ) = (a 0 : ℚ) * r ^ j) → a 0 ∣ a n → a 0 ∣ a 2 := by
  intro n a hn hseq hdiv
  obtain ⟨r, hr⟩ := hseq
  obtain ⟨k, hk⟩ := hdiv
  by_cases hzero : a 0 = 0
  · have h2q : (a 2 : ℚ) = 0 := by
      rw [hr 2 (by omega), hzero]
      simp
    have h2 : a 2 = 0 := Int.cast_eq_zero.mp h2q
    exact ⟨0, by simp [hzero, h2]⟩
  · have hA : (a 0 : ℚ) ≠ 0 := by exact_mod_cast hzero
    have hpow : r ^ n = (k : ℚ) := by
      have hdivn : (a n : ℚ) = (a 0 : ℚ) * (k : ℚ) := by exact_mod_cast hk
      rw [hr n (le_rfl)] at hdivn
      exact mul_left_cancel₀ hA hdivn
    have hden : r.den ^ n = 1 := by
      have h := congrArg Rat.den hpow
      simpa [Rat.den_pow] using h
    have hrden : r.den = 1 := by
      rcases (Nat.pow_eq_one.mp hden) with h | h
      · exact h
      · omega
    have hrint : r = (r.num : ℚ) := by
      rw [← Rat.num_div_den r]
      simp [hrden]
    have h2q := hr 2 (by omega)
    rw [hrint] at h2q
    have h2 : a 2 = a 0 * r.num ^ 2 := by exact_mod_cast h2q
    exact ⟨r.num ^ 2, h2⟩
