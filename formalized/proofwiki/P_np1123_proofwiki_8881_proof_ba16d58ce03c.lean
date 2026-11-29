module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Bolzano-Weierstrass Theorem/General Form\"", "url": "https://proofwiki.org/wiki/Bolzano-Weierstrass_Theorem/General_Form"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7ekp699e.lean"], "exit": 0}, "proof_sha256": "ba16d58ce03cf1262cd4550f112699f2608237d36a13a62582589081acd62962", "stored_at": "2026-11-24T16:00:58+00:00"}
-/

public section

/--
Every infinite [[Definition:Bounded Metric Space|bounded space]] in a [[Definition:Real Euclidean Space|real Euclidean space]] has at least one [[Definition:Limit Point (Metric Space)|limit point]].

Citation: {"source": "ProofWiki, \"Bolzano-Weierstrass Theorem/General Form\"", "url": "https://proofwiki.org/wiki/Bolzano-Weierstrass_Theorem/General_Form", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8881_a4e1ca1bc1 : ∀ (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin n))),
  Bornology.IsBounded s → s.Infinite →
    ∃ x : EuclideanSpace ℝ (Fin n), ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ s, y ≠ x ∧ dist y x < ε := by
  intro n s hs hi
  obtain ⟨x, _, hacc⟩ := hi.exists_accPt_of_subset_isCompact hs.isCompact_closure subset_closure
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨y, ⟨hy, hys⟩, hyx⟩ :=
    (accPt_iff_nhds.mp hacc) (Metric.ball x ε) (Metric.ball_mem_nhds x hε)
  exact ⟨y, hys, hyx, by simpa [Metric.mem_ball] using hy⟩
