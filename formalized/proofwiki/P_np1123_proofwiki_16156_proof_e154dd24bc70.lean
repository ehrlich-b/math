module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sum of Powers of Primitive Complex Roots of Unity\"", "url": "https://proofwiki.org/wiki/Sum_of_Powers_of_Primitive_Complex_Roots_of_Unity"}
Model: gpt-6-luna
Run ID: chunk-1124-062703-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-0llmq5mo.lean"], "exit": 0}, "proof_sha256": "e154dd24bc706e922ae4c94ef139a062fc3a2b5101bb5dbb72de7f4c5e62b0b7", "stored_at": "2026-11-24T12:00:46+00:00"}
-/

public section

/--
Let $n \in \Z_{>0}$ be a [[Definition:Strictly Positive Integer|(strictly) positive integer]].
Let $U_n$ denote the [[Definition:Complex Roots of Unity|complex $n$th roots of unity]]:
:$U_n = \set {z \in \C: z^n = 1}$
Let $\alpha = \exp \paren {\dfrac {2 k \pi i} n}$ denote a [[Definition:Primitive Complex Root of Unity|primitive complex $n$th root of unity]].
Let $s \in \Z_{>0}$ be a [[Definition:Strictly Positive Integer|(strictly) positive integer]].
Then:
{{begin-eqn}}
{{eqn | l = \sum_{j \mathop = 0}^{n - 1} \alpha^{j s}
      | r = 1 + \alpha^s + \alpha^{2 s} + \cdots + \alpha^{\paren {n - 1} s}
      | c =
}}
{{eqn | r = \begin {cases} n & : n \divides s \\ 0 & : n \nmid s \end {cases}
      | c =
}}
{{end-eqn}}
where:
:$n \divides s$ denotes that $n$ is a [[Definition:Divisor of Integer|divisor]] of $s$
:$n \nmid s$ denotes that $n$ is not a [[Definition:Divisor of Integer|divisor]] of $s$.

Citation: {"source": "ProofWiki, \"Sum of Powers of Primitive Complex Roots of Unity\"", "url": "https://proofwiki.org/wiki/Sum_of_Powers_of_Primitive_Complex_Roots_of_Unity", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16156_199be0a75c : ∀ (n s : ℕ), 0 < n → 0 < s → ∀ (α : ℂ), IsPrimitiveRoot α n → (∑ j ∈ Finset.range n, α ^ (j * s)) = (if n ∣ s then (n : ℂ) else 0) := by
  intro n s hn hs α hα
  classical
  have hterm (j : ℕ) : α ^ (j * s) = (α ^ s) ^ j := by
    rw [Nat.mul_comm j s, pow_mul]
  by_cases hdiv : n ∣ s
  · have hpow : α ^ s = 1 := (hα.pow_eq_one_iff_dvd s).2 hdiv
    have hsum : (∑ j ∈ Finset.range n, α ^ (j * s)) = (n : ℂ) := by
      calc
        ∑ j ∈ Finset.range n, α ^ (j * s) = ∑ j ∈ Finset.range n, 1 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hterm, hpow]
          simp
        _ = (n : ℂ) := by simp
    simpa [hdiv] using hsum
  · have hne : α ^ s ≠ 1 := fun h => hdiv ((hα.pow_eq_one_iff_dvd s).1 h)
    have hbn : (α ^ s) ^ n = 1 := by
      rw [← pow_mul, Nat.mul_comm s n, pow_mul, hα.pow_eq_one]
      simp
    have hsum : (∑ j ∈ Finset.range n, α ^ (j * s)) = 0 := by
      calc
        ∑ j ∈ Finset.range n, α ^ (j * s) = ∑ j ∈ Finset.range n, (α ^ s) ^ j := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hterm j
        _ = 0 := by
          rw [geom_sum_eq hne n, hbn]
          simp
    simpa [hdiv] using hsum
