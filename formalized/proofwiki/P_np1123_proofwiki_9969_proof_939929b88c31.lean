module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Hyperbolic Sine of a x over Power of x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Hyperbolic_Sine_of_a_x_over_Power_of_x"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-sse083fd.lean"], "exit": 0}, "proof_sha256": "939929b88c31c85f2e480c7796105768713352617afbf335fab52b701a511e1d", "stored_at": "2026-11-24T14:00:29+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {\sinh a x \ \mathrm d x} {x^n} = \frac {-\sinh a x} {\left({n - 1}\right) x^{n - 1} } + \frac a {n - 1} \int \frac {\cosh a x \ \mathrm d x} {x^{n - 1} } + C$

Citation: {"source": "ProofWiki, \"Primitive of Hyperbolic Sine of a x over Power of x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Hyperbolic_Sine_of_a_x_over_Power_of_x", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9969_983a1904af : ∀ (a : ℝ) (n : ℕ) (F : ℝ → ℝ) (x : ℝ),
  2 ≤ n →
  x ≠ 0 →
  HasDerivAt F (Real.cosh (a * x) / x ^ (n - 1)) x →
  HasDerivAt
    (fun y : ℝ =>
      -Real.sinh (a * y) / (((n : ℝ) - 1) * y ^ (n - 1)) +
        (a / ((n : ℝ) - 1)) * F y)
    (Real.sinh (a * x) / x ^ n) x := by
  intro a n F x hn hx hF
  let k : ℕ := n - 1
  let c : ℝ := (n : ℝ) - 1
  have hk1 : 1 ≤ k := by
    dsimp [k]
    omega
  have hnk : n = k + 1 := by
    dsimp [k]
    omega
  have hck : c = (k : ℝ) := by
    dsimp [c]
    rw [hnk]
    push_cast
    ring
  have hc0 : c ≠ 0 := by
    rw [hck]
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < k))
  have hlin : HasDerivAt (fun y : ℝ => a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have hs : HasDerivAt (fun y : ℝ => Real.sinh (a * y))
      (a * Real.cosh (a * x)) x := by
    convert (Real.hasDerivAt_sinh (a * x)).comp x hlin using 1
    · funext y
      rfl
    · ring
  have hp : HasDerivAt (fun y : ℝ => y ^ k) ((k : ℝ) * x ^ (k - 1)) x := by
    convert (hasDerivAt_id x).pow k using 1
    · rfl
    · simp
  have hden : HasDerivAt (fun y : ℝ => c * y ^ k)
      (c * ((k : ℝ) * x ^ (k - 1))) x :=
    HasDerivAt.const_mul c hp
  have hden0 : c * x ^ k ≠ 0 := mul_ne_zero hc0 (pow_ne_zero k hx)
  have hq : HasDerivAt (fun y : ℝ => -Real.sinh (a * y) / (c * y ^ k))
      ((-(a * Real.cosh (a * x)) * (c * x ^ k) -
        (-Real.sinh (a * x)) * (c * ((k : ℝ) * x ^ (k - 1)))) /
        (c * x ^ k) ^ 2) x := by
    exact hs.neg.div hden hden0
  have hadd := hq.add (hF.const_mul (a / c))
  have hderiv :
      ((-(a * Real.cosh (a * x)) * (c * x ^ k) -
        (-Real.sinh (a * x)) * (c * ((k : ℝ) * x ^ (k - 1)))) /
        (c * x ^ k) ^ 2) + (a / c) * (Real.cosh (a * x) / x ^ k) =
        Real.sinh (a * x) / x ^ n := by
    rw [hck, hnk]
    have hxpow : x ^ k = x ^ (k - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    field_simp [hx, hc0, pow_ne_zero k hx, pow_ne_zero (k - 1) hx]
    rw [pow_succ, hxpow]
    ring
  convert hadd using 1
  exact hderiv.symm
