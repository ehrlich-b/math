module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Preimage of Upper Set under Increasing Mapping is Upper\"", "url": "https://proofwiki.org/wiki/Preimage_of_Upper_Set_under_Increasing_Mapping_is_Upper"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-maemzzc3.lean"], "exit": 0}, "proof_sha256": "5f52fc4e293772d5adc19abf71c06e293b7b0d4126b1aa8932de661e5b1e1b26", "stored_at": "2026-11-24T16:01:01+00:00"}
-/

public section

/--
Let $\struct {S, \preceq}$, $\struct {T, \precsim}$ be [[Definition:Preordered Set|preordered sets]].
Let $f: S \to T$ be an [[Definition:Increasing Mapping|increasing mapping]].
Let $X \subseteq T$ be a [[Definition:Upper Set|upper]] [[Definition:Subset|subset]] of $T$.
Then $f^{-1} \sqbrk X$ is [[Definition:Upper Set|upper]]
where $f^{-1} \sqbrk X$ denotes the [[Definition:Preimage of Subset under Mapping|preimage]] of $X$ under $f$.

Citation: {"source": "ProofWiki, \"Preimage of Upper Set under Increasing Mapping is Upper\"", "url": "https://proofwiki.org/wiki/Preimage_of_Upper_Set_under_Increasing_Mapping_is_Upper", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14369_b845d790bb : ∀ {S T : Type*} [Preorder S] [Preorder T] (f : S → T), Monotone f → ∀ (X : Set T), (∀ ⦃x y⦄, x ∈ X → x ≤ y → y ∈ X) → ∀ ⦃a b : S⦄, a ≤ b → f a ∈ X → f b ∈ X := by
  intro S T _ _ f hf X hX a b hab ha
  exact hX ha (hf hab)
