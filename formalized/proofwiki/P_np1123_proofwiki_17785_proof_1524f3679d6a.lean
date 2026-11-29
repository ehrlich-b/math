module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cycle of Subsets implies Set Equality\"", "url": "https://proofwiki.org/wiki/Cycle_of_Subsets_implies_Set_Equality"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ifgi2flo.lean"], "exit": 0}, "proof_sha256": "1524f3679d6a8b46e2b2a4d5bb8008e13741780c038f67566ad9d1bce0b05492", "stored_at": "2026-11-24T17:00:46+00:00"}
-/

public section

/--
Let $A_1, A_2, \dotsc, A_n$ be [[Definition:Set|sets]].
Let:
:$\forall k \in \set {2, 3, \dotsc, n}: A_{k - 1} \subseteq A_k$
and:
:$A_n \subseteq A_1$
Then:
:$\forall j, k \in \set {1, 2, \dotsc, n}: A_j = A_k$

Citation: {"source": "ProofWiki, \"Cycle of Subsets implies Set Equality\"", "url": "https://proofwiki.org/wiki/Cycle_of_Subsets_implies_Set_Equality", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17785_ff9cba8f3d : ∀ {α : Type*} (n : ℕ) (A : ℕ → Set α), (∀ k ∈ Set.Icc 2 n, A (k - 1) ⊆ A k) → A n ⊆ A 1 → ∀ j ∈ Set.Icc 1 n, ∀ k ∈ Set.Icc 1 n, A j = A k := by
  intro α n A hstep hcycle j hj k hk
  have chain : ∀ a b, 1 ≤ a → a ≤ b → b ≤ n → A a ⊆ A b := by
    intro a b
    revert a
    induction b with
    | zero =>
        intro a ha hab hbn
        omega
    | succ b ih =>
        intro a ha hab hbn
        by_cases heq : a = b + 1
        · simp [heq]
        · have hab' : a ≤ b := by omega
          have hprev := ih a ha hab' (by omega)
          have hstep' : A b ⊆ A (b + 1) := by
            simpa using hstep (b + 1) ⟨by omega, by omega⟩
          exact hprev.trans hstep'
  rcases Set.mem_Icc.mp hj with ⟨hj1, hjn⟩
  rcases Set.mem_Icc.mp hk with ⟨hk1, hkn⟩
  have heq : ∀ i, 1 ≤ i → i ≤ n → A i = A 1 := by
    intro i hi hin
    exact Set.Subset.antisymm
      ((chain i n hi hin (by omega)).trans hcycle)
      (chain 1 i (by omega) (by omega) hin)
  exact (heq j hj1 hjn).trans (heq k hk1 hkn).symm
