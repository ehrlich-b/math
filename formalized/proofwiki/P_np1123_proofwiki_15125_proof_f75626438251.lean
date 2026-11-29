module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence of Paracompact Space which is not Compact\"", "url": "https://proofwiki.org/wiki/Existence_of_Paracompact_Space_which_is_not_Compact"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-2jtrnf1h.lean"], "exit": 0}, "proof_sha256": "f756264382510ecc1ef34b74209a306a99fd26f853888b612e7c58897fa46318", "stored_at": "2026-11-24T16:01:02+00:00"}
-/

public section

/--
There exists at least one example of a [[Definition:Paracompact Space|paracompact topological space]] which is not also a [[Definition:Compact Topological Space|compact topological space]].

Citation: {"source": "ProofWiki, \"Existence of Paracompact Space which is not Compact\"", "url": "https://proofwiki.org/wiki/Existence_of_Paracompact_Space_which_is_not_Compact", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15125_142be4367e : ∃ (X : Type) (t : TopologicalSpace X), @ParacompactSpace X t ∧ ¬ @CompactSpace X t := by
  refine ⟨ℝ, inferInstance, ?_⟩
  constructor
  · infer_instance
  · rw [Metric.compactSpace_iff_isBounded_univ]
    intro hb
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hb
    have h := hC (Set.mem_univ (0 : ℝ)) (Set.mem_univ (C + 1))
    rw [Real.dist_eq] at h
    simp only [zero_sub, abs_neg] at h
    linarith [le_abs_self (C + 1)]
