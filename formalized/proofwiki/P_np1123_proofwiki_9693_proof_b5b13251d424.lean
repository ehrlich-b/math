module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Sine of a x over Power of x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Sine_of_a_x_over_Power_of_x"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-90cvmpfo.lean"], "exit": 0}, "proof_sha256": "b5b13251d42454bf64f41ee4b7ba94bf508e5e6dcb2399650dc099fdca6cc409", "stored_at": "2026-11-24T15:01:13+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {\sin a x} {x^n} \rd x = \frac {-\sin a x} {\paren {n - 1} x^{n - 1} } + \frac a {n - 1} \int \frac {\cos a x} {x^{n - 1} } \rd x$

Citation: {"source": "ProofWiki, \"Primitive of Sine of a x over Power of x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Sine_of_a_x_over_Power_of_x", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9693_001131ab81 : ∀ (a n : ℝ) (F : ℝ → ℝ) (x : ℝ), n ≠ 1 → 0 < x → (∀ y : ℝ, 0 < y → HasDerivAt F (Real.cos (a * y) / Real.rpow y (n - 1)) y) → HasDerivAt (fun y : ℝ => -Real.sin (a * y) / ((n - 1) * Real.rpow y (n - 1)) + a / (n - 1) * F y) (Real.sin (a * x) / Real.rpow x n) x := by
  intro a n F x hn hx hF
  have hk : n - 1 ≠ 0 := sub_ne_zero.mpr hn
  have hsin : HasDerivAt (fun y : ℝ => Real.sin (a * y))
      (a * Real.cos (a * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_sin (a * x)).comp x
        ((hasDerivAt_id x).const_mul a)
  have hp : HasDerivAt (fun y : ℝ => Real.rpow y (n - 1))
      ((n - 1) * Real.rpow x ((n - 1) - 1)) x := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))
  have hden : HasDerivAt (fun y : ℝ => (n - 1) * Real.rpow y (n - 1))
      ((n - 1) * ((n - 1) * Real.rpow x ((n - 1) - 1))) x :=
    hp.const_mul (n - 1)
  have hden0 : (n - 1) * Real.rpow x (n - 1) ≠ 0 := by
    apply mul_ne_zero hk
    exact (Real.rpow_pos_of_pos hx _).ne'
  have hfirst := hsin.neg.div hden hden0
  have hsecond := (hF x hx).const_mul (a / (n - 1))
  have hsum := hfirst.add hsecond
  have hpow_succ (z : ℝ) : Real.rpow x (z + 1) = Real.rpow x z * x := by
    simpa using Real.rpow_add hx z 1
  have hrel1 : Real.rpow x (n - 1) = x * Real.rpow x ((n - 1) - 1) := by
    convert hpow_succ ((n - 1) - 1) using 1 <;> ring
  have hrel2 : Real.rpow x n = x * Real.rpow x (n - 1) := by
    convert hpow_succ (n - 1) using 1 <;> ring
  have hpow0 (z : ℝ) : Real.rpow x z ≠ 0 :=
    (Real.rpow_pos_of_pos hx z).ne'
  convert hsum using 1
  rw [hrel1, hrel2]
  field_simp [hpow0]
  rw [hrel1]
  field_simp [hpow0, hx.ne']
  simp
  ring
