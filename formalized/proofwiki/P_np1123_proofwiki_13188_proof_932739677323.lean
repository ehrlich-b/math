module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rational Power is of Exponential Order Epsilon\"", "url": "https://proofwiki.org/wiki/Rational_Power_is_of_Exponential_Order_Epsilon"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-yqi9mwfc.lean"], "exit": 0}, "proof_sha256": "932739677323da46c97b9ec042a6cdecdc7657d68ad626c466221810b5b86f88", "stored_at": "2026-11-24T14:00:30+00:00"}
-/

public section

/--
Let $r = \dfrac p q$ be a [[Definition:Rational Number|rational number]], with $p, q \in \Z: q \ne 0, r > 0$.
Then:
:$t \mapsto t^r$
is of [[Definition:Exponential Order to Real Index|exponential order $\epsilon$]] for any  $\epsilon > 0$ arbitrarily small in magnitude.

Citation: {"source": "ProofWiki, \"Rational Power is of Exponential Order Epsilon\"", "url": "https://proofwiki.org/wiki/Rational_Power_is_of_Exponential_Order_Epsilon", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13188_e5bf99b92d : ∀ (p q : ℤ) (r : ℝ), q ≠ 0 → r = (p : ℝ) / (q : ℝ) → 0 < r → ∀ ε : ℝ, 0 < ε → ∃ M T : ℝ, 0 < M ∧ ∀ t : ℝ, T ≤ t → |t ^ r| ≤ M * Real.exp (ε * t) := by
  intro p q r hq hpr hr ε hε
  have hbound : ∀ᶠ t : ℝ in Filter.atTop, |t ^ r| ≤ 1 * |Real.exp (ε * t)| := by
    simpa only [Real.norm_eq_abs] using
      (isLittleO_rpow_exp_pos_mul_atTop r hε).bound one_pos
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hbound
  refine ⟨1, T, one_pos, ?_⟩
  intro t ht
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] using hT t ht
