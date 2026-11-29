module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Division of Complex Numbers\"", "url": "https://proofwiki.org/wiki/Division_of_Complex_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-084435-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-eocdweni.lean"], "exit": 0}, "proof_sha256": "b54de5c787643b9b618047ba7ce5a61b28404806f3bdde50dce6354d84dae36c", "stored_at": "2026-11-24T15:00:51+00:00"}
-/

public section

/--
Let $z_1 := a_1 + i b_1$ and $z_2 := a_2 + i b_2$ be [[Definition:Complex Number|complex numbers]] such that $z_2 \ne 0$.
The operation of [[Definition:Complex Division|division]] is performed on $z_1$ by $z_2$ as follows:
:$\dfrac {z_1} {z_2} = \dfrac {a_1 a_2 + b_1 b_2} {a_2^2 + b_2^2} + i \dfrac {a_2 b_1 - a_1 b_2} {a_2^2 + b_2^2}$

Citation: {"source": "ProofWiki, \"Division of Complex Numbers\"", "url": "https://proofwiki.org/wiki/Division_of_Complex_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8673_4962e8bc6d : ∀ (a₁ b₁ a₂ b₂ : ℝ),
    ((a₂ : ℂ) + Complex.I * b₂) ≠ 0 →
    ((a₁ : ℂ) + Complex.I * b₁) / ((a₂ : ℂ) + Complex.I * b₂) =
      (↑((a₁ * a₂ + b₁ * b₂) / (a₂ ^ 2 + b₂ ^ 2)) : ℂ) +
        Complex.I * ↑((a₂ * b₁ - a₁ * b₂) / (a₂ ^ 2 + b₂ ^ 2) : ℝ) := by
  intro a₁ b₁ a₂ b₂ h
  have hd : a₂ ^ 2 + b₂ ^ 2 ≠ 0 := by
    intro hd
    apply h
    have ha : a₂ = 0 := (sq_eq_zero_iff).mp (by nlinarith [sq_nonneg b₂])
    have hb : b₂ = 0 := (sq_eq_zero_iff).mp (by nlinarith [sq_nonneg a₂])
    simp [ha, hb]
  apply Complex.ext
  · rw [Complex.div_re]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
    field_simp [hd]; ring
  · rw [Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
    field_simp [hd]; ring
