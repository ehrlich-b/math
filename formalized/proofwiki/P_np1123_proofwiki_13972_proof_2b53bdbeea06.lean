module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Logarithm of Divergent Product of Real Numbers/Zero\"", "url": "https://proofwiki.org/wiki/Logarithm_of_Divergent_Product_of_Real_Numbers/Zero"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-57vgii25.lean"], "exit": 0}, "proof_sha256": "2b53bdbeea0620190951f80589bf0771a0d86b581d93c98f9818ab3dffbf49db", "stored_at": "2026-11-24T14:00:31+00:00"}
-/

public section

/--
The following are equivalent:
* The [[Definition:Infinite Product|infinite product]] $\displaystyle \prod_{n \mathop = 1}^\infty a_n$ [[Definition:Divergent Product|diverges]] to $0$.
* The [[Definition:Series|series]] $\displaystyle \sum_{n \mathop = 1}^\infty \log a_n$ [[Definition:Divergent Series|diverges]] to $-\infty$.

Citation: {"source": "ProofWiki, \"Logarithm of Divergent Product of Real Numbers/Zero\"", "url": "https://proofwiki.org/wiki/Logarithm_of_Divergent_Product_of_Real_Numbers/Zero", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13972_7701f74d92 : ∀ (a : ℕ → ℝ), (∀ n, 1 ≤ n → 0 < a n) →
  (Filter.Tendsto (fun N : ℕ => Finset.prod (Finset.Icc 1 N) a) Filter.atTop (nhds (0 : ℝ)) ↔
   Filter.Tendsto (fun N : ℕ => Finset.sum (Finset.Icc 1 N) (fun n => Real.log (a n))) Filter.atTop Filter.atBot) := by
  intro a ha
  have hlog (N : ℕ) :
      Real.log (Finset.prod (Finset.Icc 1 N) a) =
        Finset.sum (Finset.Icc 1 N) (fun n => Real.log (a n)) := by
    apply Real.log_prod
    intro n hn hzero
    exact (ha n (Finset.mem_Icc.mp hn).1).ne' hzero
  have hpos (N : ℕ) : 0 < Finset.prod (Finset.Icc 1 N) a := by
    apply Finset.prod_pos
    intro n hn
    exact ha n (Finset.mem_Icc.mp hn).1
  have hexp (N : ℕ) :
      Real.exp (Finset.sum (Finset.Icc 1 N) (fun n => Real.log (a n))) =
        Finset.prod (Finset.Icc 1 N) a := by
    rw [← hlog N, Real.exp_log (hpos N)]
  constructor
  · intro hp
    have hp' : Filter.Tendsto
        (fun N : ℕ => Real.exp (Finset.sum (Finset.Icc 1 N)
          (fun n => Real.log (a n)))) Filter.atTop (nhds (0 : ℝ)) := by
      simpa only [hexp] using hp
    exact (Real.tendsto_exp_comp_nhds_zero).mp hp'
  · intro hs
    have hp' : Filter.Tendsto
        (fun N : ℕ => Real.exp (Finset.sum (Finset.Icc 1 N)
          (fun n => Real.log (a n)))) Filter.atTop (nhds (0 : ℝ)) :=
      (Real.tendsto_exp_comp_nhds_zero).mpr hs
    simpa only [hexp] using hp'
