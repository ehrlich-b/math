module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Subspace of Real Continuous Functions\"", "url": "https://proofwiki.org/wiki/Subspace_of_Real_Continuous_Functions"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ghm25o7r.lean"], "exit": 0}, "proof_sha256": "929b3e2c068e968c56c7eadf09c86923a956283095611203e13a9c0169b39067", "stored_at": "2026-11-24T13:00:30+00:00"}
-/

public section

/--
Let $\mathbb J = \set {x \in \R: a \le x \le b}$ be a [[Definition:Closed Real Interval|closed interval]] of the [[Definition:Real Number Line|real number line]] $\R$.
Let $\map \CC {\mathbb J}$ be the set of all [[Definition:Continuous Real Function|continuous real functions]] on $\mathbb J$.
Then $\struct {\map \CC {\mathbb J}, +, \times}_\R$ is a [[Definition:Vector Subspace|subspace]] of the [[Definition:Vector Space|$\R$-vector space]] $\struct {\R^{\mathbb J}, +, \times}_\R$.

Citation: {"source": "ProofWiki, \"Subspace of Real Continuous Functions\"", "url": "https://proofwiki.org/wiki/Subspace_of_Real_Continuous_Functions", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_991_1eae0d5d6f : ∀ a b : ℝ, ∃ V : Submodule ℝ ({x : ℝ // a ≤ x ∧ x ≤ b} → ℝ), ∀ f, f ∈ V ↔ Continuous f := by
  intro a b
  let V : Submodule ℝ ({x : ℝ // a ≤ x ∧ x ≤ b} → ℝ) := {
    carrier := {f | Continuous f}
    zero_mem' := continuous_const
    add_mem' := fun hf hg => hf.add hg
    smul_mem' := fun c f hf => continuous_const.mul hf
  }
  refine ⟨V, ?_⟩
  intro f
  rfl
