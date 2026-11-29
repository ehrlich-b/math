module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rationals are Dense in Compact Complement Topology\"", "url": "https://proofwiki.org/wiki/Rationals_are_Dense_in_Compact_Complement_Topology"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-q6295hgt.lean"], "exit": 0}, "proof_sha256": "cfef8b27e3e7f3eec46fb31e43b0414240a7267288e4ad966a557d5a6a43a597", "stored_at": "2026-11-24T16:00:55+00:00"}
-/

public section

/--
Let $T = \struct {\R, \tau^*}$ be the [[Definition:Compact Complement Topology|compact complement topology]] on $\R$.
Let $\Q$ be the [[Definition:Rational Number|set of rational numbers]].
Then $\Q$ is [[Definition:Everywhere Dense|everywhere dense]] in $T$.

Citation: {"source": "ProofWiki, \"Rationals are Dense in Compact Complement Topology\"", "url": "https://proofwiki.org/wiki/Rationals_are_Dense_in_Compact_Complement_Topology", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3472_e77ee8c55a : ∀ U : Set ℝ, (U = ∅ ∨ IsCompact Uᶜ) → U.Nonempty → ∃ q : ℚ, (q : ℝ) ∈ U := by
  intro U htop hne
  rcases htop with hU | hK
  · simp [hU] at hne
  · obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hnot : (n : ℝ) ∉ Uᶜ := by
      intro hncomp
      exact (not_le_of_gt hn) (by
        simpa [Metric.mem_closedBall, dist_zero_right] using hr hncomp)
    refine ⟨(n : ℚ), ?_⟩
    simpa using hnot
