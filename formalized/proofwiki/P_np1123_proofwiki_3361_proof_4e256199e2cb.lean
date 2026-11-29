module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Generating Function for Boubaker Polynomials\"", "url": "https://proofwiki.org/wiki/Generating_Function_for_Boubaker_Polynomials"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-l1p3gwly.lean"], "exit": 0}, "proof_sha256": "4e256199e2cbd53192fe1c2eef986727efdb7610ed082554a66b74f0cab23b8f", "stored_at": "2026-11-24T14:00:37+00:00"}
-/

public section

/--
The [[Definition:Boubaker Polynomials|Boubaker polynomials]], defined as:
:$B_n \left({x}\right) = \begin{cases}
1 & : n = 0 \\
x & : n = 1 \\
x^2 + 2 & : n = 2 \\
x B_{n-1} \left({x}\right) - B_{n-2} \left({x}\right) & : n > 2 \end{cases}$
have as an [[Definition:Ordinary Generating Function|ordinary generating function]]:
: $\displaystyle f_{B_n, \operatorname{ORD}} \left({x, t}\right) = \sum_{n \mathop = 0}^{\infty} B_n \left({x}\right) t^n = \frac {1 + 3 t^2} {1 + t \left({t - x}\right)}$

Citation: {"source": "ProofWiki, \"Generating Function for Boubaker Polynomials\"", "url": "https://proofwiki.org/wiki/Generating_Function_for_Boubaker_Polynomials", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3361_4474b8d1da : ∀ (x : ℝ) (B : ℕ → ℝ),
      B 0 = 1 →
      B 1 = x →
      B 2 = x ^ 2 + 2 →
      (∀ n : ℕ, 2 < n → B n = x * B (n - 1) - B (n - 2)) →
      PowerSeries.mk B *
          (1 + PowerSeries.X * (PowerSeries.X - PowerSeries.C x)) =
        1 + 3 * PowerSeries.X ^ 2 := by
  intro x B h0 h1 h2 hrec
  have hshift (p : PowerSeries ℝ) (m : ℕ) :
      PowerSeries.coeff m (p * PowerSeries.X) =
        if 1 ≤ m then PowerSeries.coeff (m - 1) p else 0 := by
    simpa only [pow_one] using PowerSeries.coeff_mul_X_pow' p 1 m
  have hconst : (3 : PowerSeries ℝ) = PowerSeries.C (3 : ℝ) := by
    change (3 : PowerSeries ℝ) = (algebraMap ℝ (PowerSeries ℝ)) (3 : ℝ)
    exact (map_natCast (algebraMap ℝ (PowerSeries ℝ)) 3).symm
  have hfactor :
      (1 + PowerSeries.X * (PowerSeries.X - PowerSeries.C x)) =
        1 + PowerSeries.X ^ 2 - PowerSeries.C x * PowerSeries.X := by
    ring
  rw [hfactor, hconst]
  apply PowerSeries.ext
  intro n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, ← mul_assoc,
    PowerSeries.coeff_mk, PowerSeries.coeff_mul_X_pow', hshift,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_C, PowerSeries.coeff_one]
  by_cases hn0 : n = 0
  · subst n
    simp [h0]
  by_cases hn1 : n = 1
  · subst n
    simp [h0, h1]
  by_cases hn2 : n = 2
  · subst n
    simp [h0, h1, h2]
    ; ring
  have hn : 2 < n := by omega
  have hnle1 : 1 ≤ n := by omega
  have hnle2 : 2 ≤ n := by omega
  have hsub : n - 2 ≠ 0 := by omega
  simp [hrec n hn, hnle1, hnle2, hn0, hsub]
  ; ring
