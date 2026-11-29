module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set Finite iff Surjection from Initial Segment of Natural Numbers\"", "url": "https://proofwiki.org/wiki/Set_Finite_iff_Surjection_from_Initial_Segment_of_Natural_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-guxaz3tc.lean"], "exit": 0}, "proof_sha256": "cfe725f4ab0f2f584ee2360e7b1097f0996926e2d9a71e49b548f0bfd74faaf0", "stored_at": "2026-11-24T15:01:18+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Then $S$ is [[Definition:Finite Set|finite]] {{iff}} for some $n \in \N$ there exists a [[Definition:Surjection|surjection]] $f: \N_{< n} \to S$.
Here, $\N_{< n}$ denotes an [[Definition:Initial Segment of Natural Numbers|initial segment of $\N$]].

Citation: {"source": "ProofWiki, \"Set Finite iff Surjection from Initial Segment of Natural Numbers\"", "url": "https://proofwiki.org/wiki/Set_Finite_iff_Surjection_from_Initial_Segment_of_Natural_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14982_b26af26a9e : ∀ {α : Type*} (S : Set α), S.Finite ↔ ∃ n : ℕ, ∃ f : Fin n → S, Function.Surjective f := by
  intro α S
  constructor
  · intro h
    let e : S ≃ Fin (@Fintype.card S h.fintype) := @Fintype.equivFin S h.fintype
    exact ⟨_, e.symm, e.symm.surjective⟩
  · rintro ⟨n, f, hf⟩
    exact Set.finite_coe_iff.mp (Finite.of_surjective f hf)
