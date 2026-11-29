module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Powers of Disjoint Permutations\"", "url": "https://proofwiki.org/wiki/Powers_of_Disjoint_Permutations"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-jhf3b63g.lean"], "exit": 0}, "proof_sha256": "13207338975dd2ca18d435df88578455ca77224348e7d7883d8243f572387c8d", "stored_at": "2026-11-24T16:00:58+00:00"}
-/

public section

/--
Let $S_n$ denote the [[Definition:Symmetric Group on n Letters|symmetric group on $n$ letters]].
Let $\rho, \sigma$ be [[Definition:Disjoint Permutations|disjoint permutations]].
Then:
: $\forall k \in \Z: \paren {\sigma \rho}^k = \sigma^k \rho^k$

Citation: {"source": "ProofWiki, \"Powers of Disjoint Permutations\"", "url": "https://proofwiki.org/wiki/Powers_of_Disjoint_Permutations", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_884_e9ee723dee : ∀ (n : ℕ) (ρ σ : Equiv.Perm (Fin n)),
    Disjoint {x : Fin n | ρ x ≠ x} {x : Fin n | σ x ≠ x} →
      ∀ k : ℤ, (σ * ρ) ^ k = σ ^ k * ρ ^ k := by
  intro n ρ σ h k
  have hd : Equiv.Perm.Disjoint ρ σ := by
    intro x
    by_cases hx : ρ x = x
    · exact Or.inl hx
    · right
      by_contra hσ
      exact (Set.disjoint_left.mp h hx) hσ
  exact hd.symm.commute.mul_zpow k
