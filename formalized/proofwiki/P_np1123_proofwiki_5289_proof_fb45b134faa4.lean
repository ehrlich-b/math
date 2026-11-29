module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Bounded Sequence in Euclidean Space has Convergent Subsequence\"", "url": "https://proofwiki.org/wiki/Bounded_Sequence_in_Euclidean_Space_has_Convergent_Subsequence"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-hi3skpmr.lean"], "exit": 0}, "proof_sha256": "fb45b134faa408de9d04aa12a1a0e37124efb0ae81463abde48d92f9f1872bdd", "stored_at": "2026-11-24T16:01:05+00:00"}
-/

public section

/--
Let $\left\langle{x_i}\right\rangle_{i \in \N}$ be a [[Definition:Bounded Sequence|bounded sequence]] in the [[Definition:Euclidean Space|Euclidean space]] $\R^n$.
Then some [[Definition:Subsequence|subsequence]] of $\left\langle{x_i}\right\rangle_{i \in \N}$ converges to a [[Definition:Limit of Sequence|limit]].

Citation: {"source": "ProofWiki, \"Bounded Sequence in Euclidean Space has Convergent Subsequence\"", "url": "https://proofwiki.org/wiki/Bounded_Sequence_in_Euclidean_Space_has_Convergent_Subsequence", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5289_deb54b8c35 : ∀ (n : ℕ) (u : ℕ → EuclideanSpace ℝ (Fin n)), Bornology.IsBounded (Set.range u) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : EuclideanSpace ℝ (Fin n), Filter.Tendsto (fun k => u (φ k)) Filter.atTop (nhds x) := by
  intro n u hu
  obtain ⟨x, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded hu (fun k => Set.mem_range_self k)
  exact ⟨φ, hφ, x, hlim⟩
