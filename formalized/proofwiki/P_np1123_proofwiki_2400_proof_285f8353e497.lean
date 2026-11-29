module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rising Sum of Binomial Coefficients\"", "url": "https://proofwiki.org/wiki/Rising_Sum_of_Binomial_Coefficients"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-wr6iccts.lean"], "exit": 0}, "proof_sha256": "285f8353e497a79a26d11c46bf96296718f8ed559452c09aea29ed1f466d5281", "stored_at": "2026-11-24T12:00:35+00:00"}
-/

public section

/--
:$\displaystyle \sum_{j \mathop = 0}^m \binom {n + j} n = \binom {n + m + 1} {n + 1} = \binom {n + m + 1} m$

Citation: {"source": "ProofWiki, \"Rising Sum of Binomial Coefficients\"", "url": "https://proofwiki.org/wiki/Rising_Sum_of_Binomial_Coefficients", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2400_bc9c414f4a : ∀ n m : ℕ,
    Finset.sum (Finset.range (m + 1)) (fun j => Nat.choose (n + j) n) =
        Nat.choose (n + m + 1) (n + 1) ∧
      Nat.choose (n + m + 1) (n + 1) = Nat.choose (n + m + 1) m := by
  intro n m
  constructor
  · simpa [Nat.add_comm] using (Nat.sum_range_add_choose m n)
  · exact Nat.choose_symm_of_eq_add (by omega)
