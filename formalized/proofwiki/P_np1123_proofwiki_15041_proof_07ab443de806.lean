module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Product of Closed Sets is Closed\"", "url": "https://proofwiki.org/wiki/Product_of_Closed_Sets_is_Closed"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-xcczyf0g.lean"], "exit": 0}, "proof_sha256": "07ab443de8067b2e0f3b3728e2baae3f570f500f17120520c784e3c760d2c873", "stored_at": "2026-11-24T13:00:31+00:00"}
-/

public section

/--
Let $\family {\struct {S_i, \tau_i} }_{i \mathop \in I}$ be a [[Definition:Indexed Family|family]] of [[Definition:Topological Space|topological spaces]] where $I$ is an arbitrary [[Definition:Indexing Set|indexing set]].
Let $\displaystyle S = \prod_{i \mathop \in I} S_i$.
Let $T = \struct {S, \TT}$ be the [[Definition:Product Space of Topological Spaces|product space]] of $\family {\struct {S_i, \tau_i} }_{i \mathop \in I}$ with [[Definition:Tychonoff Topology|Tychonoff topology]] $\TT$.
Suppose we have an [[Definition:Indexed Family|indexed family of sets]] $\family {C_i}_{i \mathop \in I}$, where each $C_i$ is [[Definition:Closed Set (Topology)|closed]] in $\struct {S_i, \tau_i}$.
Then $\displaystyle \prod_{i \mathop \in I} C_i$ is closed in $\struct {S, \TT}$.

Citation: {"source": "ProofWiki, \"Product of Closed Sets is Closed\"", "url": "https://proofwiki.org/wiki/Product_of_Closed_Sets_is_Closed", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15041_905f77311a : ∀ (I : Type*) (S : I → Type*) [∀ i, TopologicalSpace (S i)] (C : ∀ i, Set (S i)), (∀ i, IsClosed (C i)) → IsClosed {x : ∀ i, S i | ∀ i, x i ∈ C i} := by
  intro I S _ C h
  rw [show {x : ∀ i, S i | ∀ i, x i ∈ C i} = ⋂ i, (fun x : ∀ i, S i => x i) ⁻¹' C i by
    ext x
    simp]
  exact isClosed_iInter fun i => (h i).preimage (continuous_apply i)
