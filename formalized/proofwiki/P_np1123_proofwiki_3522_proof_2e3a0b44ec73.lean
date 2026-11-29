module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Inscribing Regular 15-gon in Circle\"", "url": "https://proofwiki.org/wiki/Inscribing_Regular_15-gon_in_Circle"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mhlke3ub.lean"], "exit": 0}, "proof_sha256": "2e3a0b44ec739b16852c17f5f597b101f500d43dc245247b19e4a7b4f3c1f7d9", "stored_at": "2026-11-24T14:00:38+00:00"}
-/

public section

/--
In a given [[Definition:Circle|circle]], it is possible to [[Definition:Polygon Inscribed in Circle|inscribe]] a [[Definition:Regular Polygon|regular 15-gon]].
{{:Euclid:Proposition/IV/16}}

Citation: {"source": "ProofWiki, \"Inscribing Regular 15-gon in Circle\"", "url": "https://proofwiki.org/wiki/Inscribing_Regular_15-gon_in_Circle", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3522_9e9b0dfa75 : ∀ c : ℂ, ∀ r : ℝ, 0 < r → ∃ v : Fin 15 → ℂ, ∃ z : ℂ, z ^ 15 = 1 ∧ ‖z‖ = 1 ∧ (∀ n : ℕ, 0 < n → n < 15 → z ^ n ≠ 1) ∧ (∀ i : Fin 15, v i = c + (r : ℂ) * z ^ i.val) ∧ (∀ i : Fin 15, ‖v i - c‖ = r) := by
  intro c r hr
  let z : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 15)
  let v : Fin 15 → ℂ := fun i => c + (r : ℂ) * z ^ i.val
  have hz15 : z ^ 15 = 1 := by
    dsimp [z]
    rw [← Complex.exp_natCast_mul]
    have h := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 1) (by norm_num)).2
      (by norm_num)
    convert h using 1; ring
  have hznorm : ‖z‖ = 1 := by
    dsimp [z]
    rw [show (2 * (Real.pi : ℂ) * Complex.I / 15) =
      ((2 * Real.pi / 15 : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hprimitive : ∀ n : ℕ, 0 < n → n < 15 → z ^ n ≠ 1 := by
    intro n hn hn15 hpow
    have hpow' : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * n / 15) = 1 := by
      have heq : z ^ n = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * n / 15) := by
        dsimp [z]
        rw [← Complex.exp_natCast_mul]
        exact congrArg Complex.exp (by ring)
      rw [← heq]
      exact hpow
    have hdvd : 15 ∣ n :=
      (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := n) (N := 15) (by norm_num)).mp hpow'
    have hle : 15 ≤ n := Nat.le_of_dvd hn hdvd
    omega
  refine ⟨v, z, hz15, hznorm, hprimitive, ?_, ?_⟩
  · intro i
    rfl
  · intro i
    dsimp [v]
    rw [show (c + (r : ℂ) * z ^ i.val) - c = (r : ℂ) * z ^ i.val by ring]
    rw [Complex.norm_mul, norm_pow, hznorm, one_pow, mul_one]
    exact (RCLike.norm_ofReal r).trans (abs_of_pos hr)
