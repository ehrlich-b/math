module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set of Infima for Sequence is Directed\"", "url": "https://proofwiki.org/wiki/Set_of_Infima_for_Sequence_is_Directed"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["Classical.choice"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6oicnuta.lean"], "exit": 0}, "proof_sha256": "109bbcc7815c16404dbe736fde47f4e52ab80376787eacdd79f39e756a97bfd8", "stored_at": "2026-11-24T14:00:31+00:00"}
-/

public section

/--
Let $\left({S, \vee, \wedge, \preceq}\right)$ be a [[Definition:Complete Lattice|complete lattice]].
Let $\left({A, \precsim}\right)$ be a [[Definition:Non-Empty Set|non-empty]] [[Definition:Directed Set|directed set]].
Let $Z: A \to S$ be a [[Definition:Moore-Smith Sequence|Moore-Smith sequence]].
Let $D = \left\{ {\inf \left({Z\left[{\precsim \left({j}\right)}\right]}\right): j \in A}\right\}$ be a [[Definition:Subset|subset]] of $S$.
Then $D$ is [[Definition:Directed Subset|directed]].

Citation: {"source": "ProofWiki, \"Set of Infima for Sequence is Directed\"", "url": "https://proofwiki.org/wiki/Set_of_Infima_for_Sequence_is_Directed", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14432_f4d8571b1b : ∀ {S A : Type*} [CompleteLattice S] [Preorder A] [Nonempty A]
    (Z : A → S), (∀ a b : A, ∃ c : A, a ≤ c ∧ b ≤ c) →
    let D : Set S := Set.range (fun j : A => ⨅ i : A, ⨅ (_ : j ≤ i), Z i)
    D.Nonempty ∧ ∀ x ∈ D, ∀ y ∈ D, ∃ z ∈ D, x ≤ z ∧ y ≤ z := by
  intro S A instS instA hA Z hdir
  dsimp
  let a := Classical.choice hA
  constructor
  · exact ⟨(⨅ i : A, ⨅ (_ : a ≤ i), Z i), ⟨a, rfl⟩⟩
  · intro x hx y hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    obtain ⟨c, hac, hbc⟩ := hdir a b
    have hmono : ∀ {j k : A}, j ≤ k →
        (⨅ i : A, ⨅ (_ : j ≤ i), Z i) ≤ (⨅ i : A, ⨅ (_ : k ≤ i), Z i) := by
      intro j k hjk
      apply le_iInf
      intro i
      apply le_iInf
      intro hki
      exact le_trans (iInf_le (fun i => ⨅ (_ : j ≤ i), Z i) i)
        (iInf_le (fun h : j ≤ i => Z i) (le_trans hjk hki))
    refine ⟨(⨅ i : A, ⨅ (_ : c ≤ i), Z i), ⟨c, rfl⟩, ?_, ?_⟩
    · exact hmono hac
    · exact hmono hbc
