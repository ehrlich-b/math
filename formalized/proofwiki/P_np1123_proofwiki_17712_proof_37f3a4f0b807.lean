module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sum of Sequence of n Choose 2\"", "url": "https://proofwiki.org/wiki/Sum_of_Sequence_of_n_Choose_2"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-g7aeot4r.lean"], "exit": 0}, "proof_sha256": "37f3a4f0b807afdb344fea9af144f94b64406d4d90943bbef11272295cfea996", "stored_at": "2026-11-24T17:00:46+00:00"}
-/

public section

/--
Let $n \in \Z$ be an [[Definition:Integer|integer]] such that $n > 2$.
{{begin-eqn}}
{{eqn | l = \sum_{j \mathop = 2}^n \dbinom j 2
      | r = \dbinom 2 2 + \dbinom 3 2 + \dbinom 4 2 + \dotsb + \dbinom n 2
      | c =
}}
{{eqn | r = \dbinom {n + 1} 3
      | c =
}}
{{end-eqn}}
where $\dbinom n j$ denotes a [[Definition:Binomial Coefficient|binomial coefficient]].

Citation: {"source": "ProofWiki, \"Sum of Sequence of n Choose 2\"", "url": "https://proofwiki.org/wiki/Sum_of_Sequence_of_n_Choose_2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17712_f7f47d8873 : ∀ n : ℤ, n > 2 → (∑ j ∈ Finset.Icc 2 n.toNat, Nat.choose j 2) = Nat.choose (n.toNat + 1) 3 := by
  intro n hn
  have hnonneg : 0 ≤ n := by omega
  have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnonneg
  have hs : ∀ m : ℕ, 2 ≤ m →
      (∑ j ∈ Finset.Icc 2 m, Nat.choose j 2) = Nat.choose (m + 1) 3 := by
    intro m
    induction m with
    | zero =>
        intro h
        omega
    | succ m ih =>
        intro h
        by_cases hm : 2 ≤ m
        · calc
            (∑ j ∈ Finset.Icc 2 (m + 1), Nat.choose j 2) =
                (∑ j ∈ Finset.Icc 2 m, Nat.choose j 2) + Nat.choose (m + 1) 2 := by
                  rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1)]
            _ = Nat.choose (m + 1) 3 + Nat.choose (m + 1) 2 := by rw [ih hm]
            _ = Nat.choose (m + 2) 3 := by
                  rw [show m + 2 = (m + 1) + 1 by omega]
                  simpa [Nat.add_comm] using (Nat.choose_succ_succ (m + 1) 2).symm
        · have hm1 : m = 1 := by omega
          subst m
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ 1 + 1)]
          norm_num
  exact hs n.toNat (by omega)
