module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Norms Equivalent to Absolute Value on Rational Numbers/Sufficient Condition\"", "url": "https://proofwiki.org/wiki/Norms_Equivalent_to_Absolute_Value_on_Rational_Numbers/Sufficient_Condition"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-q028xq9t.lean"], "exit": 0}, "proof_sha256": "8d8bcb2539fc2393e8775e2e83c764d57903265586fd1d79b8f146bd2d0fc095", "stored_at": "2026-11-24T15:01:00+00:00"}
-/

public section

/--
Let $\alpha \in \R_{\gt 0}$.
Let $\norm{\,\cdot\,}:\Q \to \R$ be the [[Definition:Mapping|mapping]] defined by:
:$\forall x \in \Q: \norm{x} = \size {x}^\alpha$
where $\size {x}$ is the [[Definition:Absolute Value|absolute value]] of $x$ in $\Q$.
Then:
:$\alpha \le 1 \implies \norm{\,\cdot\,}$ is a [[Definition:Norm/Division Ring|norm]] on $\Q$

Citation: {"source": "ProofWiki, \"Norms Equivalent to Absolute Value on Rational Numbers/Sufficient Condition\"", "url": "https://proofwiki.org/wiki/Norms_Equivalent_to_Absolute_Value_on_Rational_Numbers/Sufficient_Condition", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16943_25a39e7dce : ∀ (α : ℝ), 0 < α → ∀ (N : ℚ → ℝ), (∀ x : ℚ, N x = ((|x| : ℚ) : ℝ) ^ α) → α ≤ 1 → (∀ x : ℚ, 0 ≤ N x) ∧ (∀ x : ℚ, N x = 0 ↔ x = 0) ∧ N 1 = 1 ∧ (∀ x y : ℚ, N (x * y) = N x * N y) ∧ (∀ x y : ℚ, N (x + y) ≤ N x + N y) := by
  intro α hα N hN hα1
  have hpow_nonneg (x : ℚ) : 0 ≤ N x := by
    rw [hN]
    positivity
  have hzero (x : ℚ) : N x = 0 ↔ x = 0 := by
    constructor
    · intro hx
      by_contra hne
      have hp : 0 < (((|x| : ℚ) : ℝ)) := by
        exact_mod_cast (abs_pos.mpr hne)
      have : 0 < (((|x| : ℚ) : ℝ) ^ α) := Real.rpow_pos_of_pos hp _
      rw [← hN x] at this
      linarith
    · intro hx
      subst x
      rw [hN]
      simp [Real.zero_rpow, ne_of_gt hα]
  have hone : N 1 = 1 := by
    rw [hN]
    norm_num
  have hmul (x y : ℚ) : N (x * y) = N x * N y := by
    rw [hN, hN, hN, abs_mul, Rat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
  have hsubadd (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (a + b) ^ α ≤ a ^ α + b ^ α := by
    have unitpow (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ≤ t ^ α := by
      by_cases ht : t = 0
      · simp [ht, Real.zero_rpow, ne_of_gt hα]
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have hlog : Real.log t ≤ 0 := by
          calc
            Real.log t ≤ Real.log 1 := Real.log_le_log htpos ht1
            _ = 0 := Real.log_one
        have hp : 0 ≤ (1 - α) * (-Real.log t) :=
          mul_nonneg (by linarith) (by linarith)
        calc
          t = Real.exp (Real.log t) := (Real.exp_log htpos).symm
          _ ≤ Real.exp (Real.log t * α) := by
            apply Real.exp_le_exp.mpr
            nlinarith [hp]
          _ = t ^ α := (Real.rpow_def_of_pos htpos α).symm
    by_cases hs : a + b = 0
    · have hab : a = 0 ∧ b = 0 := by constructor <;> nlinarith
      simp [hab.1, hab.2, Real.zero_rpow, ne_of_gt hα]
    · have hspos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hs)
      let s : ℝ := a + b
      have hspos' : 0 < s := by dsimp [s]; exact hspos
      let t : ℝ := a / s
      let u : ℝ := b / s
      have ht0 : 0 ≤ t := div_nonneg ha hspos'.le
      have hu0 : 0 ≤ u := div_nonneg hb hspos'.le
      have ht1 : t ≤ 1 := by
        dsimp [t, s]
        rw [div_le_iff₀ hspos]
        nlinarith
      have hu1 : u ≤ 1 := by
        dsimp [u, s]
        rw [div_le_iff₀ hspos]
        nlinarith
      have hratio : t + u = 1 := by
        dsimp [t, u, s]
        field_simp [ne_of_gt hspos]
      have hta := unitpow t ht0 ht1
      have hub := unitpow u hu0 hu1
      have hprodta : s * t = a := by
        dsimp [t, s]
        field_simp [ne_of_gt hspos]
      have hprodub : s * u = b := by
        dsimp [u, s]
        field_simp [ne_of_gt hspos]
      have hpowa : a ^ α = s ^ α * t ^ α := by
        rw [← hprodta, Real.mul_rpow hspos'.le ht0]
      have hpowb : b ^ α = s ^ α * u ^ α := by
        rw [← hprodub, Real.mul_rpow hspos'.le hu0]
      calc
        (a + b) ^ α = s ^ α := by rfl
        _ ≤ s ^ α * (t ^ α + u ^ α) := by
          have hsum : 1 ≤ t ^ α + u ^ α := by nlinarith
          have hsn : 0 ≤ s ^ α := Real.rpow_nonneg hspos'.le _
          calc
            s ^ α = s ^ α * 1 := by ring
            _ ≤ s ^ α * (t ^ α + u ^ α) := mul_le_mul_of_nonneg_left hsum hsn
        _ = a ^ α + b ^ α := by
          calc
            s ^ α * (t ^ α + u ^ α) = s ^ α * t ^ α + s ^ α * u ^ α := by ring
            _ = a ^ α + b ^ α := by rw [← hpowa, ← hpowb]
  refine ⟨hpow_nonneg, hzero, hone, hmul, ?_⟩
  intro x y
  calc
    N (x + y) = (((|x + y| : ℚ) : ℝ) ^ α) := hN _
    _ ≤ ((((|x| : ℚ) : ℝ) + ((|y| : ℚ) : ℝ)) ^ α) := by
      apply Real.rpow_le_rpow (by positivity) _ (le_of_lt hα)
      exact_mod_cast abs_add_le x y
    _ ≤ (((|x| : ℚ) : ℝ) ^ α) + (((|y| : ℚ) : ℝ) ^ α) :=
      hsubadd _ _ (by positivity) (by positivity)
    _ = N x + N y := by rw [← hN x, ← hN y]
