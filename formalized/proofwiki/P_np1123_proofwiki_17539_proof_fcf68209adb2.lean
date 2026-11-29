module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Convergence of P-Series/Absolute Convergence if Real Part of p Greater than 1\"", "url": "https://proofwiki.org/wiki/Convergence_of_P-Series/Absolute_Convergence_if_Real_Part_of_p_Greater_than_1"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-1ny8r5th.lean"], "exit": 0}, "proof_sha256": "fcf68209adb293601faf12f2220ccd944afca411d702adb4bbb7923d59e6ffbc", "stored_at": "2026-11-24T17:00:45+00:00"}
-/

public section

/--
Let $\map \Re p > 1$.
Then the [[Definition:P-Series|$p$-series]]:
:$\displaystyle \sum_{n \mathop = 1}^\infty n^{-p}$
[[Definition:Absolutely Convergent Series|converges absolutely]].

Citation: {"source": "ProofWiki, \"Convergence of P-Series/Absolute Convergence if Real Part of p Greater than 1\"", "url": "https://proofwiki.org/wiki/Convergence_of_P-Series/Absolute_Convergence_if_Real_Part_of_p_Greater_than_1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17539_c393a2e44a : ∀ p : ℂ, 1 < p.re → Summable (fun n : ℕ => ‖(n + 1 : ℂ) ^ (-p)‖) := by
  intro p hp
  have hsum : Summable (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ p.re) :=
    (Real.summable_one_div_nat_add_rpow 1 p.re).2 hp
  apply hsum.congr
  intro n
  symm
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hz : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hlog : Complex.log (n + 1 : ℂ) = (Real.log ((n : ℝ) + 1) : ℂ) := by
    simpa [Nat.cast_add] using (Complex.ofReal_log hn.le).symm
  rw [hlog]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.neg_re]
  rw [abs_of_pos hn, Real.rpow_def_of_pos hn, one_div, ← Real.exp_neg]
  congr 1
  ring
