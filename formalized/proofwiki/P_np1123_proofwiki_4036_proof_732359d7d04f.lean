module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Integer Power Function is Bijective iff Index is Odd\"", "url": "https://proofwiki.org/wiki/Integer_Power_Function_is_Bijective_iff_Index_is_Odd"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-28x43rra.lean"], "exit": 0}, "proof_sha256": "732359d7d04f08188f21bcf9f36eaf71337eae0bca802fef444e0082c4db99f7", "stored_at": "2026-11-24T13:00:40+00:00"}
-/

public section

/--
Let $n \in \Z_{\ge 0}$ be a [[Definition:Positive Integer|positive integer]].
Let $f_n: \R \to \R$ be the [[Definition:Real Function|real function]] defined as:
:$\map {f_n} x = x^n$
Then $f_n$ is a [[Definition:Bijection|bijection]] {{iff}} $n$ is [[Definition:Odd Integer|odd]].

Citation: {"source": "ProofWiki, \"Integer Power Function is Bijective iff Index is Odd\"", "url": "https://proofwiki.org/wiki/Integer_Power_Function_is_Bijective_iff_Index_is_Odd", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4036_7aa67cb8ac : ∀ n : ℕ, 0 < n → (Function.Bijective (fun x : ℝ => x ^ n) ↔ Odd n) := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  constructor
  · intro hb
    rcases Nat.even_or_odd n with he | ho
    · have heq : (fun x : ℝ => x ^ n) (-1) = (fun x : ℝ => x ^ n) 1 := by
        simp [he.neg_one_pow]
      have h := hb.1 heq
      norm_num at h
    · exact ho
  · intro ho
    constructor
    · exact ho.pow_injective
    · intro y
      let M : ℝ := |y| + 1
      have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg y]
      have hyM : |y| ≤ M := by
        dsimp [M]
        linarith
      have hpow : M ≤ M ^ n := le_self_pow₀ hM hn0
      have hlo : (-M) ^ n ≤ y := by
        rw [ho.neg_pow]
        calc
          -M ^ n ≤ -M := neg_le_neg hpow
          _ ≤ -|y| := neg_le_neg hyM
          _ ≤ y := neg_abs_le y
      have hhi : y ≤ M ^ n := le_abs_self y |>.trans (hyM.trans hpow)
      have hyI : y ∈ Set.Icc ((-M) ^ n) (M ^ n) := ⟨hlo, hhi⟩
      have hmem : y ∈ (fun x : ℝ => x ^ n) '' Set.Icc (-M) M :=
        intermediate_value_Icc (by linarith [hM])
          ((continuous_id.pow n).continuousOn) hyI
      rcases hmem with ⟨x, hx, hxy⟩
      exact ⟨x, hxy⟩
