module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Number of Bits for Decimal Integer\"", "url": "https://proofwiki.org/wiki/Number_of_Bits_for_Decimal_Integer"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-193_gwct.lean"], "exit": 0}, "proof_sha256": "4bd345ad5ebd8d37fc4df88dcb85c7ef9a399ca81042904bda4efb21c7b136df", "stored_at": "2026-11-24T13:00:25+00:00"}
-/

public section

/--
Let $n \in \Z_{>0}$ be a [[Definition:Strictly Positive Integer|(strictly) positive integer]].
Let $n$ have $m$ [[Definition:Digit|digits]] when expressed in [[Definition:Decimal Notation|decimal notation]].
Then $n$ may require as many as $\ceiling {\dfrac m {\log_{10} 2} }$ [[Definition:Bit|bits]] to represent it.

Citation: {"source": "ProofWiki, \"Number of Bits for Decimal Integer\"", "url": "https://proofwiki.org/wiki/Number_of_Bits_for_Decimal_Integer", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15724_c7596dd5ea : ∀ n m : ℕ, 0 < n → m = Nat.log 10 n + 1 → Nat.log 2 n + 1 ≤ Nat.ceil ((m : ℝ) / (Real.log 2 / Real.log 10)) := by
  intro n m hn hm
  have hdec : n < 10 ^ m := by
    rw [hm]
    exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hpow : (2 : ℕ) ^ Nat.log 2 n < 10 ^ m :=
    lt_of_le_of_lt (Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)) hdec
  have hlogs : (Nat.log 2 n : ℝ) * Real.log 2 < (m : ℝ) * Real.log 10 := by
    have hreal : (2 : ℝ) ^ Nat.log 2 n < (10 : ℝ) ^ m := by exact_mod_cast hpow
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hreal
    rwa [Real.log_pow, Real.log_pow] at this
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlt : (Nat.log 2 n : ℝ) < (m : ℝ) / (Real.log 2 / Real.log 10) := by
    apply (lt_div_iff₀ (div_pos ha hb)).2
    field_simp
    simpa [mul_comm] using hlogs
  have hc : Nat.log 2 n < Nat.ceil ((m : ℝ) / (Real.log 2 / Real.log 10)) :=
    Nat.lt_ceil.mpr hlt
  exact Nat.succ_le_of_lt hc
