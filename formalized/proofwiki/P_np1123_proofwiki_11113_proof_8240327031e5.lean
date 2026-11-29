module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Real Sequence is Cauchy iff Convergent\"", "url": "https://proofwiki.org/wiki/Real_Sequence_is_Cauchy_iff_Convergent"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-_u5hgubd.lean"], "exit": 0}, "proof_sha256": "8240327031e51782b23aa56563993e4795e8383d61028bcda4a6fc625d79b3ea", "stored_at": "2026-11-24T15:00:53+00:00"}
-/

public section

/--
Let $\sequence {a_n}$ be a [[Definition:Real Sequence|sequence in $\R$]].
Then $\sequence {a_n}$ is a [[Definition:Real Cauchy Sequence|Cauchy sequence]] {{iff}} it is [[Definition:Convergent Real Sequence|convergent]].

Citation: {"source": "ProofWiki, \"Real Sequence is Cauchy iff Convergent\"", "url": "https://proofwiki.org/wiki/Real_Sequence_is_Cauchy_iff_Convergent", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11113_91d7a67679 : ∀ a : ℕ → ℝ, CauchySeq a ↔ ∃ x : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |a n - x| < ε := by
  intro a
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ha
    exact ⟨x, by simpa only [Metric.tendsto_atTop, Real.dist_eq] using hx⟩
  · rintro ⟨x, hx⟩
    apply Filter.Tendsto.cauchySeq
    rw [Metric.tendsto_atTop]
    simpa only [Real.dist_eq] using hx
