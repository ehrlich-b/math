module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Heine-Borel Theorem/Euclidean Space\"", "url": "https://proofwiki.org/wiki/Heine-Borel_Theorem/Euclidean_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-c1bj1si0.lean"], "exit": 0}, "proof_sha256": "1dc97ceacdaa8350a1f987abc39a6f078ee4452b05f6d67635d8c0912e88db55", "stored_at": "2026-11-24T13:00:28+00:00"}
-/

public section

/--
Let $n \in \N_{> 0}$.
Let $C$ be a [[Definition:Metric Subspace|subspace]] of the [[Definition:Euclidean Space|Euclidean space]] $\R^n$.
Then $C$ is [[Definition:Closed Set (Topology)|closed]] and [[Definition:Bounded Metric Space|bounded]] {{iff}} it is [[Definition:Compact Topological Space|compact]].

Citation: {"source": "ProofWiki, \"Heine-Borel Theorem/Euclidean Space\"", "url": "https://proofwiki.org/wiki/Heine-Borel_Theorem/Euclidean_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5955_7ab12eee81 : ∀ n : ℕ, 0 < n → ∀ C : Set (EuclideanSpace ℝ (Fin n)), (IsClosed C ∧ Bornology.IsBounded C) ↔ IsCompact C := by
  intro n hn C
  exact (@Metric.isCompact_iff_isClosed_bounded _ C inferInstance
    (FiniteDimensional.proper ℝ _)).symm
