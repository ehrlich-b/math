module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ordering Cycle implies Equality/General Case\"", "url": "https://proofwiki.org/wiki/Ordering_Cycle_implies_Equality/General_Case"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-259lumue.lean"], "exit": 0}, "proof_sha256": "922de50784b6c4ea6b914b5409cbec7151351bcf4cac7867aaccd55cb9f8b7bd", "stored_at": "2026-11-24T16:00:56+00:00"}
-/

public section

/--
Let $\left({S,\preceq}\right)$ be an [[Definition:Ordered Set|ordered set]].
Let $x_0, x_1, \dots, x_n \in S$.
Suppose that for $k = 0, 1, \dots, n - 1: x_k \preceq x_{k+1}$.
Suppose also that $x_n \preceq x_0$.
Then $x_0 = x_1 = \dots = x_n$.

Citation: {"source": "ProofWiki, \"Ordering Cycle implies Equality/General Case\"", "url": "https://proofwiki.org/wiki/Ordering_Cycle_implies_Equality/General_Case", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7138_88a55de8ec : ∀ {α : Type*} [PartialOrder α] (n : Nat) (x : Nat → α), (∀ k, k < n → x k ≤ x (k + 1)) → x n ≤ x 0 → ∀ k, k ≤ n → x k = x 0 := by
  intro α inst n x hstep hlast k hk
  have hsegment : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j := by
    intro i j hij hjn
    induction j generalizing i with
    | zero =>
        have hi : i = 0 := by omega
        subst i
        exact le_rfl
    | succ j ih =>
        by_cases hij' : i ≤ j
        · exact le_trans (ih i hij' (by omega)) (hstep j (by omega))
        · have hi : i = j + 1 := by omega
          subst i
          exact le_rfl
  exact le_antisymm ((hsegment k n hk le_rfl).trans hlast)
    (hsegment 0 k (Nat.zero_le _) hk)
