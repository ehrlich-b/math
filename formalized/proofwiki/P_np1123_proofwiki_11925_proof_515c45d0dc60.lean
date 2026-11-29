module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Lower Bound is Lower Bound for Subset\"", "url": "https://proofwiki.org/wiki/Lower_Bound_is_Lower_Bound_for_Subset"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-17b7cj2d.lean"], "exit": 0}, "proof_sha256": "515c45d0dc600dccc74f7a127bd185e1b57e11f6f2957f0dfa5b369f88ddd6bd", "stored_at": "2026-11-24T15:01:16+00:00"}
-/

public section

/--
Let $\struct {S, \preceq}$ be a [[Definition:Preordered Set|preordered set]].
Let $A, B$ be [[Definition:Subset|subsets]] of $S$ such that
:$B \subseteq A$
Let $L$ be an [[Definition:Element|element]] of $S$.
Let $L$ be a [[Definition:Lower Bound of Set|lower bound]] for $A$.
Then $L$ is a [[Definition:Lower Bound of Set|lower bound]] for $B$.

Citation: {"source": "ProofWiki, \"Lower Bound is Lower Bound for Subset\"", "url": "https://proofwiki.org/wiki/Lower_Bound_is_Lower_Bound_for_Subset", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11925_3b021886ab : ∀ {S : Type*} [Preorder S] (A B : Set S), B ⊆ A → (L : S) → (∀ x ∈ A, L ≤ x) → ∀ x ∈ B, L ≤ x := by
  intro S _ A B h L hL x hx
  exact hL x (h hx)
