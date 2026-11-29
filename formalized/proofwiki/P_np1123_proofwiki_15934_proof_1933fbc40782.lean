module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Numerator of p-1th Harmonic Number is Divisible by Prime p\"", "url": "https://proofwiki.org/wiki/Numerator_of_p-1th_Harmonic_Number_is_Divisible_by_Prime_p"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-563gtwlp.lean"], "exit": 0}, "proof_sha256": "1933fbc4078241f1d68979efcf38b414901a3701250711de05f4b925773e5a5b", "stored_at": "2026-11-24T16:01:02+00:00"}
-/

public section

/--
Let $p$ be an [[Definition:Odd Prime|odd prime]].
Consider the [[Definition:Harmonic Number|harmonic number]] $H_{p - 1}$ expressed in [[Definition:Canonical Form of Rational Number|canonical form]].
The [[Definition:Numerator|numerator]] of $H_{p - 1}$ is [[Definition:Divisor of Integer|divisible]] by $p$.

Citation: {"source": "ProofWiki, \"Numerator of p-1th Harmonic Number is Divisible by Prime p\"", "url": "https://proofwiki.org/wiki/Numerator_of_p-1th_Harmonic_Number_is_Divisible_by_Prime_p", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15934_5e5da317ef : ∀ p : ℕ, p.Prime → p % 2 = 1 →
    (p : ℤ) ∣ ((∑ k ∈ Finset.range (p - 1), (1 : ℚ) / (k + 1)).num) := by
  intro p hp hodd
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  let n := p - 1
  have hn : n + 1 = p := by
    dsimp [n]
    omega
  let d : ℕ → ℕ := fun k => 2 * (k + 1) * (n - 1 - k + 1)
  let q : ℚ := ∑ k ∈ Finset.range n, ((d k : ℚ)⁻¹)
  let S : ℚ := ∑ k ∈ Finset.range n, ((↑(k + 1) : ℚ)⁻¹)
  have hreflect : (∑ k ∈ Finset.range n, ((↑(n - 1 - k + 1) : ℚ)⁻¹)) = S := by
    simpa [S] using (Finset.sum_range_reflect (fun i => ((↑(i + 1) : ℚ)⁻¹)) n)
  have hpair : S + S = (p : ℚ) *
      (∑ k ∈ Finset.range n, ((↑((k + 1) * (n - 1 - k + 1)) : ℚ)⁻¹)) := by
    calc
      S + S = S + (∑ k ∈ Finset.range n, ((↑(n - 1 - k + 1) : ℚ)⁻¹)) := by
        exact congrArg (fun x : ℚ => S + x) hreflect.symm
      _ = ∑ k ∈ Finset.range n,
          (((↑(k + 1) : ℚ)⁻¹) + ((↑(n - 1 - k + 1) : ℚ)⁻¹)) := by
        dsimp [S]
        rw [← Finset.sum_add_distrib]
      _ = ∑ k ∈ Finset.range n,
          (p : ℚ) * ((↑((k + 1) * (n - 1 - k + 1)) : ℚ)⁻¹) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hsum : k + 1 + (n - 1 - k + 1) = p := by
          have hk' : k < n := Finset.mem_range.mp hk
          omega
        have hy : 0 < n - 1 - k + 1 := by
          have hyEq : n - 1 - k + 1 = n - (k + 1) + 1 := by omega
          rw [hyEq]
          exact Nat.succ_pos _
        have hx : 0 < k + 1 := by omega
        have hxq : (↑(k + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx)
        have hyq : (↑(n - 1 - k + 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy)
        have hsumq : (↑(k + 1) : ℚ) + (↑(n - 1 - k + 1) : ℚ) = p := by
          exact_mod_cast hsum
        rw [← hsumq]
        field_simp [hxq, hyq]
        push_cast
        ring
      _ = (p : ℚ) * (∑ k ∈ Finset.range n,
          ((↑((k + 1) * (n - 1 - k + 1)) : ℚ)⁻¹)) := by
        rw [Finset.mul_sum]
  have hqtwice : (2 : ℚ) * q =
      ∑ k ∈ Finset.range n, ((↑((k + 1) * (n - 1 - k + 1)) : ℚ)⁻¹) := by
    dsimp [q, d]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hx : 0 < k + 1 := by omega
    have hy : 0 < n - 1 - k + 1 := by
      have hyEq : n - 1 - k + 1 = n - (k + 1) + 1 := by omega
      rw [hyEq]
      exact Nat.succ_pos _
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hx),
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy)]
  have hS : S = (p : ℚ) * q := by
    nlinarith [hpair, hqtwice]
  have hterm : ∀ k ∈ Finset.range n, 0 < d k := by
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    dsimp [d]
    have hx : 0 < k + 1 := by omega
    have hy : 0 < n - 1 - k + 1 := by
      have hyEq : n - 1 - k + 1 = n - (k + 1) + 1 := by omega
      rw [hyEq]
      exact Nat.succ_pos _
    exact Nat.mul_pos (Nat.mul_pos (by decide) hx) hy
  have hterm_not_dvd : ∀ k ∈ Finset.range n, ¬ p ∣ d k := by
    intro k hk hd
    have hk' : k < n := Finset.mem_range.mp hk
    have hxlt : k + 1 < p := by omega
    have hylt : n - 1 - k + 1 < p := by omega
    have htwo : ¬ p ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega
    have hx : ¬ p ∣ k + 1 := by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    have hy : ¬ p ∣ n - 1 - k + 1 := by
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    dsimp [d] at hd
    rcases hp.dvd_mul.mp hd with hleft | hy'
    · rcases hp.dvd_mul.mp hleft with htwo' | hx'
      · exact htwo htwo'
      · exact hx hx'
    · exact hy hy'
  have hprod_not_dvd : ¬ p ∣ ∏ k ∈ Finset.range n, d k := by
    have haux : ∀ s : Finset ℕ, (∀ k ∈ s, ¬ p ∣ d k) → ¬ p ∣ ∏ k ∈ s, d k := by
      intro s hs
      induction s using Finset.induction_on with
      | empty =>
          intro h
          have := Nat.le_of_dvd (by decide : 0 < 1) h
          omega
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          intro h
          rcases hp.dvd_mul.mp h with h₁ | h₂
          · exact hs a (Finset.mem_insert_self a s) h₁
          · exact ih (by
              intro k hk
              exact hs k (Finset.mem_insert_of_mem hk)) h₂
    apply haux
    exact hterm_not_dvd
  have hdenbound : ∀ s : Finset ℕ,
      (∀ k ∈ s, 0 < d k) →
      (∑ k ∈ s, ((d k : ℚ)⁻¹)).den ∣ ∏ k ∈ s, d k := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        have hpos : 0 < d a := hs a (Finset.mem_insert_self a s)
        have hs' : ∀ k ∈ s, 0 < d k := by
          intro k hk
          exact hs k (Finset.mem_insert_of_mem hk)
        have ih' := ih hs'
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have hden : ((d a : ℚ)⁻¹).den = d a := Rat.inv_natCast_den_of_pos hpos
        calc
          (((↑(d a) : ℚ)⁻¹) + (∑ k ∈ s, ((d k : ℚ)⁻¹))).den ∣
              ((↑(d a) : ℚ)⁻¹).den * (∑ k ∈ s, ((d k : ℚ)⁻¹)).den :=
            Rat.add_den_dvd _ _
          _ = d a * (∑ k ∈ s, ((d k : ℚ)⁻¹)).den := by rw [hden]
          _ ∣ d a * ∏ k ∈ s, d k := Nat.mul_dvd_mul_left _ ih'
  have hqden_not : ¬ p ∣ q.den := by
    intro h
    have hbound := hdenbound (Finset.range n) (by
      intro k hk
      exact hterm k hk)
    dsimp [q] at h
    exact hprod_not_dvd (Nat.dvd_trans h hbound)
  have hqcop : Nat.Coprime p q.den := hp.coprime_iff_not_dvd.mpr hqden_not
  have hnum : ((p : ℚ) * q).num = (p : ℤ) * q.num := by
    have hcop : Nat.Coprime (((p : ℤ) * q.num).natAbs) q.den := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_left]
      exact ⟨hqcop, q.reduced⟩
    rw [Rat.mul_num]
    simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_mul,
      Int.natAbs_natCast, Nat.one_mul]
    have hgcd : Nat.gcd (p * q.num.natAbs) q.den = 1 := by
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using hcop
    rw [hgcd]
    simp
  have htarget : (∑ k ∈ Finset.range (p - 1), (1 : ℚ) / (k + 1)) = S := by
    dsimp [S, n]
    simp [one_div, Nat.cast_add]
  rw [htarget, hS, hnum]
  exact dvd_mul_right _ _
