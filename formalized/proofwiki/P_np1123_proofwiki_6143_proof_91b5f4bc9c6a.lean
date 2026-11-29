module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Complements of Components of Two-Component Partition form Partition\"", "url": "https://proofwiki.org/wiki/Complements_of_Components_of_Two-Component_Partition_form_Partition"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-e5vlt0gx.lean"], "exit": 0}, "proof_sha256": "91b5f4bc9c6a92a5fa9e612574761edf5e0fba35528c014501b9c54e7e667723", "stored_at": "2026-11-24T16:01:06+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]] with at least two [[Definition:Element|elements]].
Let $A, B \subseteq S$.
Let $\complement_S$ denote the [[Definition:Relative Complement|complement relative to $S$]].
$A \mid B$ is a [[Definition:Set Partition|partition]] of $S$ {{iff}} $\relcomp S A \mid \relcomp S B$ is a [[Definition:Set Partition|partition]] of $S$.

Citation: {"source": "ProofWiki, \"Complements of Components of Two-Component Partition form Partition\"", "url": "https://proofwiki.org/wiki/Complements_of_Components_of_Two-Component_Partition_form_Partition", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6143_35eb675e16 : ∀ {α : Type*} (S A B : Set α),
    (∃ x y : α, x ∈ S ∧ y ∈ S ∧ x ≠ y) →
    A ⊆ S → B ⊆ S →
    ((A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S) ↔
      ((S \ A).Nonempty ∧ (S \ B).Nonempty ∧
        Disjoint (S \ A) (S \ B) ∧ (S \ A) ∪ (S \ B) = S)) := by
  intro α S A B htwo hAS hBS
  constructor
  · rintro ⟨hAn, hBn, hDis, hUnion⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hBn with ⟨b, hb⟩
      exact ⟨b, hBS hb, fun hbA => (Set.disjoint_left.mp hDis) hbA hb⟩
    · rcases hAn with ⟨a, ha⟩
      exact ⟨a, hAS ha, fun haB => (Set.disjoint_left.mp hDis) ha haB⟩
    · apply Set.disjoint_left.mpr
      intro x hxA hxB
      have hxAB : x ∈ A ∪ B := hUnion.symm ▸ hxA.1
      rcases Set.mem_or_mem_of_mem_union hxAB with hx | hx
      · exact hxA.2 hx
      · exact hxB.2 hx
    · ext x
      constructor
      · rintro (hx | hx)
        · exact hx.1
        · exact hx.1
      · intro hxS
        have hxAB : x ∈ A ∪ B := hUnion.symm ▸ hxS
        rcases Set.mem_or_mem_of_mem_union hxAB with hxA | hxB
        · right
          exact ⟨hxS, fun hxB => (Set.disjoint_left.mp hDis) hxA hxB⟩
        · left
          exact ⟨hxS, fun hxA => (Set.disjoint_left.mp hDis) hxA hxB⟩
  · rintro ⟨hNA, hNB, hDis, hUnion⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hNB with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rcases hx with ⟨hxS, hxNotB⟩
      by_contra hxNotA
      exact (Set.disjoint_left.mp hDis) ⟨hxS, hxNotA⟩ ⟨hxS, hxNotB⟩
    · rcases hNA with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      rcases hx with ⟨hxS, hxNotA⟩
      by_contra hxNotB
      exact (Set.disjoint_left.mp hDis) ⟨hxS, hxNotA⟩ ⟨hxS, hxNotB⟩
    · apply Set.disjoint_left.mpr
      intro x hxA hxB
      have hxS : x ∈ S := hAS hxA
      have hxComp : x ∈ (S \ A) ∪ (S \ B) := hUnion.symm ▸ hxS
      rcases Set.mem_or_mem_of_mem_union hxComp with hxNotA | hxNotB
      · exact hxNotA.2 hxA
      · exact hxNotB.2 hxB
    · ext x
      constructor
      · intro hx
        rcases Set.mem_or_mem_of_mem_union hx with hxA | hxB
        · exact hAS hxA
        · exact hBS hxB
      · intro hxS
        have hxComp : x ∈ (S \ A) ∪ (S \ B) := hUnion.symm ▸ hxS
        rcases Set.mem_or_mem_of_mem_union hxComp with hxNotA | hxNotB
        · right
          by_contra hxB
          exact (Set.disjoint_left.mp hDis) hxNotA ⟨hxS, hxB⟩
        · left
          by_contra hxA
          exact (Set.disjoint_left.mp hDis) ⟨hxS, hxA⟩ hxNotB
