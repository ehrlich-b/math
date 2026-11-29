module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Product Space is T3 iff Factor Spaces are T3/Factor Spaces are T3 implies Product Space is T3\"", "url": "https://proofwiki.org/wiki/Product_Space_is_T3_iff_Factor_Spaces_are_T3/Factor_Spaces_are_T3_implies_Product_Space_is_T3"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-dypnpxqh.lean"], "exit": 0}, "proof_sha256": "71e31406d8da02e5ec52842a6b8258805a2b531af5861e14e2605252110f0877", "stored_at": "2026-11-24T16:01:12+00:00"}
-/

public section

/--
Let $\mathbb S = \family {\struct {S_\alpha, \tau_\alpha} }_{\alpha \mathop \in I}$ be an [[Definition:Indexed Family|indexed family]] of [[Definition:Non-Empty Set|non-empty]] [[Definition:Topological Space|topological spaces]] for $\alpha$ in some [[Definition:Indexing Set|indexing set]] $I$.
Let $\displaystyle T = \struct{S, \tau} = \displaystyle \prod_{\alpha \mathop \in I} \struct {S_\alpha, \tau_\alpha}$ be the [[Definition:Product Space of Topological Spaces|product space]] of $\mathbb S$.
For each $\alpha \in I$, let $\struct{S_\alpha, \tau_\alpha}$ be a [[Definition:T3 Space|$T_3$ space]].
Then $T$ is a [[Definition:T3 Space|$T_3$ space]].

Citation: {"source": "ProofWiki, \"Product Space is T3 iff Factor Spaces are T3/Factor Spaces are T3 implies Product Space is T3\"", "url": "https://proofwiki.org/wiki/Product_Space_is_T3_iff_Factor_Spaces_are_T3/Factor_Spaces_are_T3_implies_Product_Space_is_T3", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18766_a6298973cb : ∀ (I : Type*) (S : I → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, Nonempty (S i)] [∀ i, T3Space (S i)], T3Space (∀ i, S i) := by
  intros
  infer_instance
