module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Norm of Eisenstein Integer\"", "url": "https://proofwiki.org/wiki/Norm_of_Eisenstein_Integer"}
Model: gpt-6-luna
Run ID: chunk-1124-082513-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-kv_md1py.lean"], "exit": 0}, "proof_sha256": "c4faef4fe743d2bd5ba28e08fcf090628e3b9dc391865d07ca867ca55196cca3", "stored_at": "2026-11-24T14:00:36+00:00"}
-/

public section

/--
Let $\alpha$ be an [[Definition:Eisenstein Integer|Eisenstein integer]].
That is, $\alpha = a + b \omega$ for some $a, b \in \Z$, where $\omega = e^{2\pi i /3}$.
Then:
:$\cmod \alpha^2 = a^2 - a b + b^2$
where $\cmod {\, \cdot \,}$ denotes the [[Definition:Complex Modulus|modulus]] of a [[Definition:Complex Number|complex number]].

Citation: {"source": "ProofWiki, \"Norm of Eisenstein Integer\"", "url": "https://proofwiki.org/wiki/Norm_of_Eisenstein_Integer", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7397_501f670ea1 : ∀ (a b : ℤ), (‖(a : ℂ) + (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)‖) ^ 2 = (a : ℝ) ^ 2 - (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  intro a b
  let θ : ℝ := 2 * Real.pi / 3
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = (θ : ℂ) * Complex.I := by
    dsimp [θ]
    norm_num [div_eq_mul_inv]
    ring
  have hθ : θ = Real.pi - Real.pi / 3 := by
    dsimp [θ]
    ring
  have hcos : Real.cos θ = -(1 : ℝ) / 2 := by
    rw [hθ, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hre : (Complex.exp ((θ : ℂ) * Complex.I)).re = -(1 : ℝ) / 2 := by
    rw [Complex.exp_ofReal_mul_I_re, hcos]
  have hsin : Real.sin θ ^ 2 = 3 / 4 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
  rw [Complex.sq_norm, harg, Complex.normSq_add]
  simp [hre, Complex.normSq_apply]
  ring_nf
  rw [hsin]
  ring
