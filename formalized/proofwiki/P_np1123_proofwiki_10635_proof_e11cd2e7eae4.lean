module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power of Real Number between Zero and One is Bounded\"", "url": "https://proofwiki.org/wiki/Power_of_Real_Number_between_Zero_and_One_is_Bounded"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-93xhao4l.lean"], "exit": 0}, "proof_sha256": "e11cd2e7eae4085859351e6961c44fb0f8dd925ad6d1b8e83f95cface4cee1a9", "stored_at": "2026-11-24T15:00:57+00:00"}
-/

public section

/--
Let $x \in \R$ be a [[Definition:Real Number|real number]].
Let $0 < x < 1$.
Let [[Definition:Set|set]] $S = \set {x^n: n \in \N}$.
Then:
:$\inf S = 0$
and:
:$\sup S = 1$
where $\inf S$ and $\sup S$ are the [[Definition:Infimum of Set|infimum]] and [[Definition:Supremum of Set|supremum]] of $S$ respectively.

Citation: {"source": "ProofWiki, \"Power of Real Number between Zero and One is Bounded\"", "url": "https://proofwiki.org/wiki/Power_of_Real_Number_between_Zero_and_One_is_Bounded", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10635_613feac736 : ∀ x : ℝ, 0 < x → x < 1 → sInf (Set.range (fun n : ℕ => x ^ n)) = 0 ∧ sSup (Set.range (fun n : ℕ => x ^ n)) = 1 := by
  intro x hx0 hx1
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx1
  constructor
  · apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    · exact ⟨x ^ 0, ⟨0, rfl⟩⟩
    · intro y hy
      rcases hy with ⟨n, rfl⟩
      exact pow_nonneg hx0.le n
    · intro w hw
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 w hw)
      exact ⟨x ^ N, ⟨N, rfl⟩, hN N le_rfl⟩
  · apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    · exact ⟨x ^ 0, ⟨0, rfl⟩⟩
    · intro y hy
      rcases hy with ⟨n, rfl⟩
      exact pow_le_one₀ hx0.le hx1.le
    · intro w hw
      exact ⟨x ^ 0, ⟨0, rfl⟩, by simpa using hw⟩
