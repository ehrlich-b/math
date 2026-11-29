module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ideal of External Direct Sum of Rings\"", "url": "https://proofwiki.org/wiki/Ideal_of_External_Direct_Sum_of_Rings"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-s_3wrht8.lean"], "exit": 0}, "proof_sha256": "c5e11bf88cb4d57373b7c24d7810e390e1a819b6b237cb458902ebc7d9c9cfc7", "stored_at": "2026-11-24T13:00:34+00:00"}
-/

public section

/--
Let $\left({R_1, +_1, \circ_1}\right), \left({R_2, +_2, \circ_2}\right), \ldots, \left({R_n, +_n, \circ_n}\right)$ be [[Definition:Ring (Abstract Algebra)|rings]].
Let
:$\displaystyle \left({R, +, \circ}\right) = \prod_{k \mathop = 1}^n \left({R_k, +_k, \circ_k}\right)$
be their [[Definition:Ring Direct Product|direct product]].
For each $k \in \left[{1 \,.\,.\, n}\right]$, let:
:$R\,'_k = \left\{{\left({x_1, \ldots, x_n}\right) \in R: \forall j \ne k: x_j = 0}\right\}$
Then:
: $\forall k \in \left[{1 \,.\,.\, n}\right]: R\,'_k$ is an ideal of $R$.

Citation: {"source": "ProofWiki, \"Ideal of External Direct Sum of Rings\"", "url": "https://proofwiki.org/wiki/Ideal_of_External_Direct_Sum_of_Rings", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2506_1f6a39c823 : ∀ (n : ℕ) (R : Fin n → Type*) [∀ i, Ring (R i)] (k : Fin n), ∃ I : Ideal (∀ i, R i), (I : Set (∀ i, R i)) = {x | ∀ j, j ≠ k → x j = 0} := by
  intro n R hR k
  let I : Ideal (∀ i, R i) := {
    carrier := {x | ∀ j, j ≠ k → x j = 0}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy j hj
      simp [hx j hj, hy j hj]
    smul_mem' := by
      intro a x hx j hj
      simp [hx j hj]
  }
  exact ⟨I, rfl⟩
