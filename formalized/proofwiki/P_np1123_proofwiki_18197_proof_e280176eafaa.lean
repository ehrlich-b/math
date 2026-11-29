module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Open and Closed Balls in P-adic Numbers are Clopen in P-adic Metric\"", "url": "https://proofwiki.org/wiki/Open_and_Closed_Balls_in_P-adic_Numbers_are_Clopen_in_P-adic_Metric"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-u4jl_vym.lean"], "exit": 0}, "proof_sha256": "e280176eafaadbdccc512ae3c3a5829f69cc41890910d34d49bab8eaf29fbc3b", "stored_at": "2026-11-24T14:00:25+00:00"}
-/

public section

/--
Let $p$ be a [[Definition:Prime Number|prime number]].
Let $\struct {\Q_p, \norm {\,\cdot\,}_p}$ be the [[Definition:P-adic Number|$p$-adic numbers]].
Let $a \in \Q_p$.
Let $n \in \Z$.
Then the [[Definition:Open Ball in P-adic Numbers|open ball]] $\map {B_{p^{-n}}} a$ and [[Definition:Closed Ball in P-adic Numbers|closed ball]] $\map {B^-_{p^{-n}}} a$ are [[Definition:Clopen (Topology)|clopen]] in the [[Definition:P-adic Metric|$p$-adic metric]].

Citation: {"source": "ProofWiki, \"Open and Closed Balls in P-adic Numbers are Clopen in P-adic Metric\"", "url": "https://proofwiki.org/wiki/Open_and_Closed_Balls_in_P-adic_Numbers_are_Clopen_in_P-adic_Metric", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18197_ae1978c410 : ∀ (p : ℕ) [Fact p.Prime], ∀ (a : ℚ_[p]) (n : ℤ), IsClopen (Metric.ball a ((p : ℝ) ^ (-(n : ℝ)))) ∧ IsClopen (Metric.closedBall a ((p : ℝ) ^ (-(n : ℝ)))) := by
  intro p hp a n
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hr : (p : ℝ) ^ (-(n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
  exact ⟨by simpa using IsUltrametricDist.isClopen_ball a ((p : ℝ) ^ (-(n : ℝ))),
    by simpa using IsUltrametricDist.isClopen_closedBall a hr⟩
