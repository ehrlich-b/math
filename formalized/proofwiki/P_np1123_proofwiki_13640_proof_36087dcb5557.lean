module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Smallest Odd Number not of form 2 a squared plus p\"", "url": "https://proofwiki.org/wiki/Smallest_Odd_Number_not_of_form_2_a_squared_plus_p"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-p9h0p5ly.lean"], "exit": 0}, "proof_sha256": "36087dcb5557bcf32b87c021ed40a45d457e94db125c927ba77acde996f16a52", "stored_at": "2026-11-24T13:00:31+00:00"}
-/

public section

/--
$17$ is the smallest [[Definition:Odd Number|odd number]] $n$ greater than $3$ which cannot be expressed in the form:
:$n = 2 a^2 + p$
where:
:$p$ is [[Definition:Prime Number|prime]]
:$a \in \Z_{>0}$ is a [[Definition:Strictly Positive Integer|(strictly) positive integer]].

Citation: {"source": "ProofWiki, \"Smallest Odd Number not of form 2 a squared plus p\"", "url": "https://proofwiki.org/wiki/Smallest_Odd_Number_not_of_form_2_a_squared_plus_p", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13640_ce5bffd12e : ((∃ k : ℕ, 17 = 2 * k + 1) ∧ 3 < 17 ∧ ¬ (∃ a p : ℕ, 0 < a ∧ Nat.Prime p ∧ 17 = 2 * a ^ 2 + p)) ∧ ∀ n : ℕ, (∃ k : ℕ, n = 2 * k + 1) → 3 < n → (¬ (∃ a p : ℕ, 0 < a ∧ Nat.Prime p ∧ n = 2 * a ^ 2 + p)) → 17 ≤ n := by
  constructor
  · refine ⟨⟨8, by norm_num⟩, by norm_num, ?_⟩
    rintro ⟨a, p, ha, hp, h⟩
    have ha2 : a ≤ 2 := by nlinarith
    interval_cases a
    · have hp15 : p = 15 := by
        have hs : 17 = 2 + p := by simpa using h
        omega
      norm_num [hp15] at hp
    · have hp9 : p = 9 := by
        have hs : 17 = 8 + p := by simpa using h
        omega
      norm_num [hp9] at hp
  · intro n hnodd hgt hnr
    by_contra hnot
    have hnlt : n < 17 := by omega
    obtain ⟨k, hk⟩ := hnodd
    have hklt : k < 8 := by omega
    interval_cases k
    · rw [hk] at hgt
      norm_num at hgt
    · rw [hk] at hgt
      norm_num at hgt
    · rw [hk] at hnr
      exact hnr ⟨1, 3, by norm_num, by norm_num, by norm_num⟩
    · rw [hk] at hnr
      exact hnr ⟨1, 5, by norm_num, by norm_num, by norm_num⟩
    · rw [hk] at hnr
      exact hnr ⟨1, 7, by norm_num, by norm_num, by norm_num⟩
    · rw [hk] at hnr
      exact hnr ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
    · rw [hk] at hnr
      exact hnr ⟨1, 11, by norm_num, by norm_num, by norm_num⟩
    · rw [hk] at hnr
      exact hnr ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
