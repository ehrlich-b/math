module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cardinality of Finite Set is Well-Defined\"", "url": "https://proofwiki.org/wiki/Cardinality_of_Finite_Set_is_Well-Defined"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ihi_zq04.lean"], "exit": 0}, "proof_sha256": "b7810a89790e252a1654eb806d7ed999e0dbf53a8093d59f6d002f25d3de5cd2", "stored_at": "2026-11-24T16:00:57+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Finite Set|finite set]].
Then there is a unique [[Definition:Natural Number|natural number]] $n$ such that $S \sim \N_n$, where:
:$\sim$ represents [[Definition:Set Equivalence|set equivalence]]
and:
:$\N_n = \set {0, 1, \dotsc, n - 1}$ is the [[Definition:Initial Segment of Natural Numbers|initial segment of $\N$]] determined by $n$.

Citation: {"source": "ProofWiki, \"Cardinality of Finite Set is Well-Defined\"", "url": "https://proofwiki.org/wiki/Cardinality_of_Finite_Set_is_Well-Defined", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7347_ee03f36f68 : ∀ {α : Type*} (S : Set α), S.Finite → ∃! n : ℕ, Nonempty (↥S ≃ Fin n) := by
  intro α S hS
  let f : Fintype S := hS.fintype
  refine ⟨@Fintype.card S f, ⟨@Fintype.equivFin S f⟩, ?_⟩
  intro n hn
  rcases hn with ⟨e⟩
  simpa using (@Fintype.card_congr S (Fin n) f inferInstance e).symm
