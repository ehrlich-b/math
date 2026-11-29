module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ordering on Real Numbers from Decimal Expansion\"", "url": "https://proofwiki.org/wiki/Ordering_on_Real_Numbers_from_Decimal_Expansion"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-jzf3x79y.lean"], "exit": 0}, "proof_sha256": "f5d3a2790963fd1c4777a0a56b1994f7888b0e0ea36916b5544dccf179ef71f8", "stored_at": "2026-11-24T16:01:11+00:00"}
-/

public section

/--
Let $x, y \in \R$ be [[Definition:Real Number|real numbers]].
Let $x$ and $y$ be expressed by their [[Definition:Decimal Expansion|decimal expansions]]:
{{begin-eqn}}
{{eqn | l = x
      | r = m \cdotp d_1 d_2 d_3 \ldots
}}
{{eqn | l = y
      | r = n \cdotp e_1 e_2 e_3 \ldots
      | c =
}}
{{end-eqn}}
Let $\preccurlyeq$ be the [[Definition:Lexicographic Order|lexicographic ordering]] on $\R$ defined as:
:$x \preccurlyeq y$ {{iff}}:
::$m \prec n$
:or:
::$m = n$ and $\exists k \in \Z_{>0}: \left({\forall j: 1 \le j < k: d_j = e_j}\right) \land d_k < e_k$
:or:
::$m = n$ and $\forall j \in \Z_{>0}: d_j = e_j$.
Then:
: $x \le y$
where $\le$ denotes the [[Definition:Usual Ordering|usual ordering]] on $\R$.

Citation: {"source": "ProofWiki, \"Ordering on Real Numbers from Decimal Expansion\"", "url": "https://proofwiki.org/wiki/Ordering_on_Real_Numbers_from_Decimal_Expansion", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15709_df3da42e42 : ∀ (x y : ℝ) (m n : ℤ) (d e : ℕ → ℕ),
  (∀ j : ℕ, 0 < j → d j ≤ 9) →
  (∀ j : ℕ, 0 < j → e j ≤ 9) →
  x = (m : ℝ) + ∑' k : ℕ, (d (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1) →
  y = (n : ℝ) + ∑' k : ℕ, (e (k + 1) : ℝ) / (10 : ℝ) ^ (k + 1) →
  (m < n ∨
    (m = n ∧ ∃ k : ℕ, 0 < k ∧
      (∀ j : ℕ, 1 ≤ j → j < k → d j = e j) ∧ d k < e k) ∨
    (m = n ∧ ∀ j : ℕ, 0 < j → d j = e j)) →
  x ≤ y := by
  intro x y m n d e hd he hx hy h
  let a : ℕ → Fin 10 := fun i => ⟨d (i + 1), by
    have := hd (i + 1) (by omega)
    omega⟩
  let b : ℕ → Fin 10 := fun i => ⟨e (i + 1), by
    have := he (i + 1) (by omega)
    omega⟩
  have hxv : x = (m : ℝ) + Real.ofDigits a := by
    rw [hx, Real.ofDigits]
    congr 1
  have hyv : y = (n : ℝ) + Real.ofDigits b := by
    rw [hy, Real.ofDigits]
    congr 1
  rcases h with hmn | (⟨hmn, k, hk, hpre, hdiff⟩ | ⟨hmn, heq⟩)
  · calc
      x = (m : ℝ) + Real.ofDigits a := hxv
      _ ≤ (m : ℝ) + 1 := add_le_add_right (Real.ofDigits_le_one a) (m : ℝ)
      _ ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
      _ ≤ (n : ℝ) + Real.ofDigits b := by
        exact le_add_of_nonneg_right (Real.ofDigits_nonneg b)
      _ = y := hyv.symm
  ·
    have hpref : ∀ i < k - 1, a i = b i := by
      intro i hi
      apply Fin.ext
      have h := hpre (i + 1) (by omega) (by omega)
      simpa [a, b] using h
    have hprefsum :
        (∑ i ∈ Finset.range (k - 1), Real.ofDigitsTerm a i) =
        (∑ i ∈ Finset.range (k - 1), Real.ofDigitsTerm b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Real.ofDigitsTerm, hpref i (Finset.mem_range.mp hi)]
    let aa : ℕ → Fin 10 := fun i => a (i + (k - 1))
    let bb : ℕ → Fin 10 := fun i => b (i + (k - 1))
    have hfirst : (aa 0 : ℝ) + 1 ≤ (bb 0 : ℝ) := by
      change (d (0 + (k - 1) + 1) : ℝ) + 1 ≤ (e (0 + (k - 1) + 1) : ℝ)
      have hi : 0 + (k - 1) + 1 = k := by omega
      rw [hi]
      exact_mod_cast (Nat.succ_le_of_lt hdiff)
    let aat : ℕ → Fin 10 := fun i => aa (i + 1)
    let bbt : ℕ → Fin 10 := fun i => bb (i + 1)
    have hda : Real.ofDigits aa = (aa 0 : ℝ) * (10 : ℝ)⁻¹ +
        (10 : ℝ)⁻¹ * Real.ofDigits aat := by
      simpa [Real.ofDigitsTerm, aat] using (Real.ofDigits_eq_sum_add_ofDigits aa 1)
    have hdb : Real.ofDigits bb = (bb 0 : ℝ) * (10 : ℝ)⁻¹ +
        (10 : ℝ)⁻¹ * Real.ofDigits bbt := by
      simpa [Real.ofDigitsTerm, bbt] using (Real.ofDigits_eq_sum_add_ofDigits bb 1)
    have htail : Real.ofDigits aa ≤ Real.ofDigits bb := by
      rw [hda, hdb]
      nlinarith [hfirst, Real.ofDigits_nonneg aat, Real.ofDigits_le_one aat,
        Real.ofDigits_nonneg bbt]
    have hdecA := Real.ofDigits_eq_sum_add_ofDigits a (k - 1)
    have hdecB := Real.ofDigits_eq_sum_add_ofDigits b (k - 1)
    rw [hxv, hyv, hmn, hdecA, hdecB, hprefsum]
    have hcoef : 0 ≤ ((10 : ℝ) ^ (k - 1))⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left htail hcoef
    calc
      (n : ℝ) + ((∑ i ∈ Finset.range (k - 1), Real.ofDigitsTerm b i) +
          ((10 : ℝ) ^ (k - 1))⁻¹ * Real.ofDigits aa) =
          ((n : ℝ) + ∑ i ∈ Finset.range (k - 1), Real.ofDigitsTerm b i) +
            ((10 : ℝ) ^ (k - 1))⁻¹ * Real.ofDigits aa := by ring
      _ ≤ ((n : ℝ) + ∑ i ∈ Finset.range (k - 1), Real.ofDigitsTerm b i) +
            ((10 : ℝ) ^ (k - 1))⁻¹ * Real.ofDigits bb := add_le_add_right hmul _
      _ = (n : ℝ) + ((∑ i ∈ Finset.range (k - 1), Real.ofDigitsTerm b i) +
            ((10 : ℝ) ^ (k - 1))⁻¹ * Real.ofDigits bb) := by ring
  · have hab : a = b := by
      funext i
      apply Fin.ext
      exact heq (i + 1) (by omega)
    rw [hxv, hyv, hmn, hab]
