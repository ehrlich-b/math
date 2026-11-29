module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closed Form for Triangular Numbers\"", "url": "https://proofwiki.org/wiki/Closed_Form_for_Triangular_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-rtgkn3so.lean"], "exit": 0}, "proof_sha256": "3d7899da675100ea7244d4764fdcb4d3ec28025ab3a61674d7bae87198f8d6af", "stored_at": "2026-11-24T16:01:09+00:00"}
-/

public section

/--
The [[Definition:Closed-Form Expression|closed-form expression]] for the $n$th [[Definition:Triangular Number|triangular number]] is:
:$\displaystyle T_n = \sum_{i \mathop = 1}^n i = \frac {n \paren {n + 1} } 2$

Citation: {"source": "ProofWiki, \"Closed Form for Triangular Numbers\"", "url": "https://proofwiki.org/wiki/Closed_Form_for_Triangular_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_0_c69558412c : ∀ n : ℕ, (∑ i ∈ Finset.Icc 1 n, i) = n * (n + 1) / 2 := by
  intro n
  have h : (∑ i ∈ Finset.Icc 1 n, i) * 2 = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega) (fun i : ℕ => i)]
      nlinarith
  rw [← h, Nat.mul_div_cancel _ (by omega)]
