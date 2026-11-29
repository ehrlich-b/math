module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Increasing Union of Subrings is Subring\"", "url": "https://proofwiki.org/wiki/Increasing_Union_of_Subrings_is_Subring"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-1vzmakxz.lean"], "exit": 0}, "proof_sha256": "55c88fd7ee60f6e978db0fd178dbf9dfa7dad9e499411daf533b545c089ac7b5", "stored_at": "2026-11-24T13:00:39+00:00"}
-/

public section

/--
Let $R$ be a [[Definition:Ring (Abstract Algebra)|ring]].
Let $S_0 \subseteq S_1 \subseteq S_2 \subseteq \ldots \subseteq S_i \subseteq \ldots$ be [[Definition:Subring|subrings]] of $R$.
Then the [[Definition:Increasing Union|increasing union]] $S$:
:$\displaystyle S = \bigcup_{i \mathop \in \N} S_i$
is a [[Definition:Subring|subring]] of $R$.

Citation: {"source": "ProofWiki, \"Increasing Union of Subrings is Subring\"", "url": "https://proofwiki.org/wiki/Increasing_Union_of_Subrings_is_Subring", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2560_9a6afa9d42 : ∀ {R : Type*} [Ring R] (S : ℕ → Subring R), (∀ i, S i ≤ S (i + 1)) → ∃ T : Subring R, (T : Set R) = ⋃ i : ℕ, (S i : Set R) := by
  intro R _ S h
  have hmono : ∀ i j, i ≤ j → S i ≤ S j := by
    intro i j hij
    rcases Nat.le.dest hij with ⟨k, rfl⟩
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans (ih (Nat.le_add_right _ _)) (h (i + k))
  let T : Subring R :=
    { carrier := ⋃ i : ℕ, (S i : Set R)
      zero_mem' := Set.mem_iUnion.mpr ⟨0, (S 0).zero_mem⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, (S 0).one_mem⟩
      add_mem' := by
        intro x y hx hy
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
        refine Set.mem_iUnion.mpr ⟨max i j, ?_⟩
        exact (S (max i j)).add_mem (hmono i (max i j) (Nat.le_max_left _ _) hi) (hmono j (max i j) (Nat.le_max_right _ _) hj)
      neg_mem' := by
        intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, (S i).neg_mem hi⟩
      mul_mem' := by
        intro x y hx hy
        rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp hy with ⟨j, hj⟩
        refine Set.mem_iUnion.mpr ⟨max i j, ?_⟩
        exact (S (max i j)).mul_mem (hmono i (max i j) (Nat.le_max_left _ _) hi) (hmono j (max i j) (Nat.le_max_right _ _) hj) }
  exact ⟨T, rfl⟩
