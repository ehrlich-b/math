module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Smallest Fourth Power which is Sum of 5 Fourth Powers\"", "url": "https://proofwiki.org/wiki/Smallest_Fourth_Power_which_is_Sum_of_5_Fourth_Powers"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o3cd249b.lean"], "exit": 0}, "proof_sha256": "39ffaea5ee60c766b0887955024e3d81259cbaa6ef3b2f011373f655186d2148", "stored_at": "2026-11-24T16:01:02+00:00"}
-/

public section

/--
$625$ is the smallest [[Definition:Fourth Power|fourth power]] which is the [[Definition:Integer Addition|sum]] of $5$ [[Definition:Fourth Power|fourth powers]]:
:$625 = 5^4 = 2^4 + 2^4 + 3^4 + 4^4 + 4^4$

Citation: {"source": "ProofWiki, \"Smallest Fourth Power which is Sum of 5 Fourth Powers\"", "url": "https://proofwiki.org/wiki/Smallest_Fourth_Power_which_is_Sum_of_5_Fourth_Powers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14482_31cb14f296 : (625 : ℕ) = 5 ^ 4 ∧ 5 ^ 4 = 2 ^ 4 + 2 ^ 4 + 3 ^ 4 + 4 ^ 4 + 4 ^ 4 ∧ ∀ n : ℕ, (∃ m : ℕ, n = m ^ 4) → (∃ a b c d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ n = a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 + e ^ 4) → 625 ≤ n := by
  constructor
  · norm_num
  constructor
  · norm_num
  · intro n hn hs
    rcases hn with ⟨m, rfl⟩
    rcases hs with ⟨a, b, c, d, e, ha, hb, hc, hd, he, hs⟩
    have fourth_pos (x : ℕ) (hx : 0 < x) : 1 ≤ x ^ 4 := by
      have := pow_pos hx 4
      omega
    have hA := fourth_pos a ha
    have hB := fourth_pos b hb
    have hC := fourth_pos c hc
    have hD := fourth_pos d hd
    have hE := fourth_pos e he
    have hAr : a ^ 4 + 4 ≤ m ^ 4 := by omega
    have hBr : b ^ 4 + 4 ≤ m ^ 4 := by omega
    have hCr : c ^ 4 + 4 ≤ m ^ 4 := by omega
    have hDr : d ^ 4 + 4 ≤ m ^ 4 := by omega
    have hEr : e ^ 4 + 4 ≤ m ^ 4 := by omega
    have powSmall (k x : ℕ) (hx : x ^ 4 + 4 ≤ k ^ 4) : x < k := by
      by_contra h
      have hk : k ≤ x := by omega
      have hp : k ^ 4 ≤ x ^ 4 := by gcongr
      omega
    by_contra hgoal
    have hm : m ≤ 4 := by
      by_contra h
      have h5 : 5 ≤ m := by omega
      have hp : 5 ^ 4 ≤ m ^ 4 := by gcongr
      norm_num at hp
      omega
    interval_cases m
    · norm_num at hs
      omega
    · norm_num at hs
      omega
    · norm_num at hs hAr hBr hCr hDr hEr
      have ha1 : a ≤ 1 := by have := powSmall 2 a (by omega); omega
      have hb1 : b ≤ 1 := by have := powSmall 2 b (by omega); omega
      have hc1 : c ≤ 1 := by have := powSmall 2 c (by omega); omega
      have hd1 : d ≤ 1 := by have := powSmall 2 d (by omega); omega
      have he1 : e ≤ 1 := by have := powSmall 2 e (by omega); omega
      have hae : a = 1 := by omega
      have hbe : b = 1 := by omega
      have hce : c = 1 := by omega
      have hde : d = 1 := by omega
      have hee : e = 1 := by omega
      rw [hae, hbe, hce, hde, hee] at hs
      norm_num at hs
    · norm_num at hs hAr hBr hCr hDr hEr
      have ha2 : a ≤ 2 := by have := powSmall 3 a (by omega); omega
      have hb2 : b ≤ 2 := by have := powSmall 3 b (by omega); omega
      have hc2 : c ≤ 2 := by have := powSmall 3 c (by omega); omega
      have hd2 : d ≤ 2 := by have := powSmall 3 d (by omega); omega
      have he2 : e ≤ 2 := by have := powSmall 3 e (by omega); omega
      have hap : a ^ 4 ≤ 2 ^ 4 := by gcongr
      have hbp : b ^ 4 ≤ 2 ^ 4 := by gcongr
      have hcp : c ^ 4 ≤ 2 ^ 4 := by gcongr
      have hdp : d ^ 4 ≤ 2 ^ 4 := by gcongr
      have hep : e ^ 4 ≤ 2 ^ 4 := by gcongr
      norm_num at hap hbp hcp hdp hep hs
      omega
    · norm_num at hs hAr hBr hCr hDr hEr
      have ha3 : a ≤ 3 := by have := powSmall 4 a (by omega); omega
      have hb3 : b ≤ 3 := by have := powSmall 4 b (by omega); omega
      have hc3 : c ≤ 3 := by have := powSmall 4 c (by omega); omega
      have hd3 : d ≤ 3 := by have := powSmall 4 d (by omega); omega
      have he3 : e ≤ 3 := by have := powSmall 4 e (by omega); omega
      have hra : a ^ 4 % 16 = 0 ∨ a ^ 4 % 16 = 1 := by
        interval_cases a <;> norm_num at *
      have hrb : b ^ 4 % 16 = 0 ∨ b ^ 4 % 16 = 1 := by
        interval_cases b <;> norm_num at *
      have hrc : c ^ 4 % 16 = 0 ∨ c ^ 4 % 16 = 1 := by
        interval_cases c <;> norm_num at *
      have hrd : d ^ 4 % 16 = 0 ∨ d ^ 4 % 16 = 1 := by
        interval_cases d <;> norm_num at *
      have hre : e ^ 4 % 16 = 0 ∨ e ^ 4 % 16 = 1 := by
        interval_cases e <;> norm_num at *
      have hda : a ^ 4 = a ^ 4 % 16 + 16 * (a ^ 4 / 16) := by omega
      have hdb : b ^ 4 = b ^ 4 % 16 + 16 * (b ^ 4 / 16) := by omega
      have hdc : c ^ 4 = c ^ 4 % 16 + 16 * (c ^ 4 / 16) := by omega
      have hdd : d ^ 4 = d ^ 4 % 16 + 16 * (d ^ 4 / 16) := by omega
      have hde : e ^ 4 = e ^ 4 % 16 + 16 * (e ^ 4 / 16) := by omega
      have hra0 : a ^ 4 % 16 = 0 := by omega
      have hrb0 : b ^ 4 % 16 = 0 := by omega
      have hrc0 : c ^ 4 % 16 = 0 := by omega
      have hrd0 : d ^ 4 % 16 = 0 := by omega
      have hre0 : e ^ 4 % 16 = 0 := by omega
      have hae : a = 2 := by interval_cases a <;> norm_num at *
      have hbe : b = 2 := by interval_cases b <;> norm_num at *
      have hce : c = 2 := by interval_cases c <;> norm_num at *
      have hde : d = 2 := by interval_cases d <;> norm_num at *
      have hee : e = 2 := by interval_cases e <;> norm_num at *
      rw [hae, hbe, hce, hde, hee] at hs
      norm_num at hs
