module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cauchy Sequence Is Eventually Bounded Away From Non-Limit\"", "url": "https://proofwiki.org/wiki/Cauchy_Sequence_Is_Eventually_Bounded_Away_From_Non-Limit"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-j2cpjjlh.lean"], "exit": 0}, "proof_sha256": "93f1cdaabcc1df522559ce556e459ead542bc3647ad09ea1fd67372514d5f16e", "stored_at": "2026-11-24T16:01:13+00:00"}
-/

public section

/--
Let $\struct {R, \norm {\, \cdot \,} }$ be a [[Definition:Normed Division Ring |normed division ring]].
Let $\sequence {x_n}$ be a [[Definition:Cauchy Sequence in Normed Division Ring|Cauchy sequence in $R$]].
Suppose $\sequence {x_n}$ does not [[Definition:Convergent Sequence in Normed Division Ring|converge]] to $l \in R$, then:
:$\exists K \in \N$ and $C \in \R_{>0}: \forall n > K: C < \norm {x_n - l}$

Citation: {"source": "ProofWiki, \"Cauchy Sequence Is Eventually Bounded Away From Non-Limit\"", "url": "https://proofwiki.org/wiki/Cauchy_Sequence_Is_Eventually_Bounded_Away_From_Non-Limit", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16402_debde6730b : ∀ {R : Type*} [NormedDivisionRing R] (x : ℕ → R) (l : R),
    CauchySeq x → ¬ Filter.Tendsto x Filter.atTop (nhds l) →
    ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n > K → C < ‖x n - l‖ := by
  intro R _ x l hc hnot
  by_contra h
  push Not at h
  have ht : Filter.Tendsto x Filter.atTop (nhds l) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hc) (ε / 2) hε2
    obtain ⟨n, hn, hnDist⟩ := h N (ε / 2) hε2
    have hnDist' : dist (x n) l ≤ ε / 2 := by
      rw [dist_eq_norm]
      exact hnDist
    filter_upwards [Filter.eventually_atTop.2 ⟨N, fun m hm => by
      calc
        dist (x m) l ≤ dist (x m) (x n) + dist (x n) l := dist_triangle _ _ _
        _ < ε := by
          have hmn := hN m hm n (le_of_lt hn)
          linarith
    ⟩] with m hm
    exact hm
  exact hnot ht
