module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Odd Function Times Even Function is Odd\"", "url": "https://proofwiki.org/wiki/Odd_Function_Times_Even_Function_is_Odd"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-hxw93w8n.lean"], "exit": 0}, "proof_sha256": "0a3e521881d53b0d57c1a4042bf7c81230f9892695d6f1918ff5e78d5ad0078e", "stored_at": "2026-11-24T16:01:09+00:00"}
-/

public section

/--
Let $X \subset \R$ be a [[Definition:Symmetric Set of Real Numbers|symmetric set of real numbers]]:
:$\forall x \in X: -x \in X$
Let $f: X \to \R$ be an [[Definition:Odd Function|odd function]].
Let $g: X \to \R$ be an [[Definition:Even Function|even function]].
Let $f \cdot g$ denote the [[Definition:Pointwise Multiplication of Real-Valued Functions|pointwise product]] of $f$ and $g$.
Then $\paren {f \cdot g}: X \to \R$ is an [[Definition:Odd Function|odd function]].

Citation: {"source": "ProofWiki, \"Odd Function Times Even Function is Odd\"", "url": "https://proofwiki.org/wiki/Odd_Function_Times_Even_Function_is_Odd", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11142_4e057a290b : ∀ (X : Set ℝ), ∀ (hX : ∀ x ∈ X, -x ∈ X), ∀ (f g : X → ℝ), (∀ x : X, f ⟨-(x : ℝ), hX (x : ℝ) x.property⟩ = -f x) → (∀ x : X, g ⟨-(x : ℝ), hX (x : ℝ) x.property⟩ = g x) → ∀ x : X, (fun y : X => f y * g y) ⟨-(x : ℝ), hX (x : ℝ) x.property⟩ = -(f x * g x) := by
  intro X hX f g hf hg x
  change f ⟨-(x : ℝ), hX (x : ℝ) x.property⟩ * g ⟨-(x : ℝ), hX (x : ℝ) x.property⟩ = -(f x * g x)
  rw [hf x, hg x]
  exact neg_mul _ _
