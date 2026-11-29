module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Intersection is Empty and Union is Universe if Sets are Complementary\"", "url": "https://proofwiki.org/wiki/Intersection_is_Empty_and_Union_is_Universe_if_Sets_are_Complementary"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-v758k03c.lean"], "exit": 0}, "proof_sha256": "0b07291206830e0946e8f94e464189f555325a7975a10b222bb55322783aba9a", "stored_at": "2026-11-24T15:01:01+00:00"}
-/

public section

/--
Let $A$ and $B$ be [[Definition:Subset|subsets]] of a [[Definition:Universal Set|universe]] $\Bbb U$.
Then:
:$A \cap B = \O$ and $A \cup B = \Bbb U$
{{iff}}:
:$B = \relcomp {\Bbb U} A$
where $\relcomp {\Bbb U} A$ denotes the [[Definition:Set Complement|complement]] of $A$ with respect to $\Bbb U$.

Citation: {"source": "ProofWiki, \"Intersection is Empty and Union is Universe if Sets are Complementary\"", "url": "https://proofwiki.org/wiki/Intersection_is_Empty_and_Union_is_Universe_if_Sets_are_Complementary", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17916_f34ca194ab : ∀ {α : Type*} (U A B : Set α), A ⊆ U → B ⊆ U → ((A ∩ B = ∅ ∧ A ∪ B = U) ↔ B = U \ A) := by
  intro α U A B hAU hBU
  constructor
  · rintro ⟨hdisj, hunion⟩
    ext x
    constructor
    · intro hx
      refine ⟨hBU hx, ?_⟩
      intro hAx
      have hxAB : x ∈ A ∩ B := ⟨hAx, hx⟩
      rw [hdisj] at hxAB
      exact hxAB
    · intro hx
      have hxUnion : x ∈ A ∪ B := by rw [hunion]; exact hx.1
      rcases hxUnion with hAx | hBx
      · exact (hx.2 hAx).elim
      · exact hBx
  · intro hEq
    constructor
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hAx, hBx⟩
        have hxDiff : x ∈ U \ A := by rw [← hEq]; exact hBx
        exact (hxDiff.2 hAx).elim
      · intro hFalse
        exact hFalse.elim
    · ext x
      constructor
      · intro hx
        rcases hx with hAx | hBx
        · exact hAU hAx
        · exact hBU hBx
      · intro hxU
        by_cases hAx : x ∈ A
        · exact Or.inl hAx
        · right
          rw [hEq]
          exact ⟨hxU, hAx⟩
