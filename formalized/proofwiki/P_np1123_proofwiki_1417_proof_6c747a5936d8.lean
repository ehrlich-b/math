module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Convergent Subsequence of Cauchy Sequence\"", "url": "https://proofwiki.org/wiki/Convergent_Subsequence_of_Cauchy_Sequence"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-_mvz40gc.lean"], "exit": 0}, "proof_sha256": "6c747a5936d8f636252e9ca00f8825855fe03f057afef8943298667e778b83c7", "stored_at": "2026-11-24T13:00:34+00:00"}
-/

public section

/--
Let $\left({A, d}\right)$ be a [[Definition:Metric Space|metric space]].
Let $\left\langle{x_n}\right\rangle_{n \in \N}$ be a [[Definition:Cauchy Sequence (Metric Space)|Cauchy sequence]] in $A$.
Let $x \in A$.
Then $\left\langle{x_n}\right\rangle$ [[Definition:Convergent Sequence (Metric Space)|converges]] to $x$ {{iff}} it has a [[Definition:Subsequence|subsequence]] that [[Definition:Convergent Sequence (Metric Space)|converges]] to $x$.

Citation: {"source": "ProofWiki, \"Convergent Subsequence of Cauchy Sequence\"", "url": "https://proofwiki.org/wiki/Convergent_Subsequence_of_Cauchy_Sequence", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1417_f37c0aecc6 : ∀ {A : Type*} [MetricSpace A] (u : ℕ → A) (x : A), CauchySeq u → (Filter.Tendsto u Filter.atTop (nhds x) ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (fun n => u (φ n)) Filter.atTop (nhds x)) := by
  intro A _ u x hu
  constructor
  · intro h
    refine ⟨id, (fun _ _ h => h), ?_⟩
    simpa using h
  · rintro ⟨φ, hφ, hlim⟩
    exact tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop hlim
