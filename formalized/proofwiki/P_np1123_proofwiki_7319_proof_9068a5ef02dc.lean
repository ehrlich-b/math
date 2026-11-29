module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closure is Smallest Closed Successor\"", "url": "https://proofwiki.org/wiki/Closure_is_Smallest_Closed_Successor"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-vcmddz9o.lean"], "exit": 0}, "proof_sha256": "9068a5ef02dc6f71fb8759ca511f7f25b6fea32ef4ab5217ab352b69bd918be1", "stored_at": "2026-11-24T15:01:10+00:00"}
-/

public section

/--
Let $\struct {S, \preceq}$ be an [[Definition:Ordered Set|ordered set]].
Let $f: S \to S$ be a [[Definition:Closure Operator (Order Theory)|closure operator]] on $S$.
Let $x \in S$.
Then $\map f x$ is the [[Definition:Smallest Element|smallest]] [[Definition:Closed Element|closed element]] that [[Definition:Succeed|succeeds]] $x$.

Citation: {"source": "ProofWiki, \"Closure is Smallest Closed Successor\"", "url": "https://proofwiki.org/wiki/Closure_is_Smallest_Closed_Successor", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7319_cbf5a0f9fc : ∀ {S : Type*} [PartialOrder S] (f : S → S),
    (∀ a b : S, a ≤ b → f a ≤ f b) →
    (∀ a : S, a ≤ f a) →
    (∀ a : S, f (f a) = f a) →
    ∀ x : S, x ≤ f x ∧ f (f x) = f x ∧
      ∀ y : S, f y = y → x ≤ y → f x ≤ y := by
  intro S inst f hmono hle hidem x
  exact ⟨hle x, hidem x, fun y hy hxy => (hmono x y hxy).trans (le_of_eq hy)⟩
