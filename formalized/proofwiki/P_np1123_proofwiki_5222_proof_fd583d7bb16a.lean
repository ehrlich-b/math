module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"B-Algebra Identity: xy=x(0(0y))\"", "url": "https://proofwiki.org/wiki/B-Algebra_Identity:_xy=x(0(0y))"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-p5116j6_.lean"], "exit": 0}, "proof_sha256": "fd583d7bb16a89979d6230371072fa9cd0c6512d154cc0151b34286e1b2da8bc", "stored_at": "2026-11-24T12:00:41+00:00"}
-/

public section

/--
Let $\left({X, \circ}\right)$ be a [[Definition:B-Algebra|$B$-algebra]].
Then:
:$\forall x,y \in X: x \circ y = x \circ\left({0 \circ\left({ 0 \circ y}\right)}\right)$

Citation: {"source": "ProofWiki, \"B-Algebra Identity: xy=x(0(0y))\"", "url": "https://proofwiki.org/wiki/B-Algebra_Identity:_xy=x(0(0y))", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5222_2810135647 : ∀ (X : Type*) (op : X → X → X) (zero : X),
  (∀ x : X, op x x = zero) →
  (∀ x : X, op x zero = x) →
  (∀ x y z : X, op (op x y) z = op x (op z (op zero y))) →
  ∀ x y : X, op x y = op x (op zero (op zero y)) := by
  intro X op zero hxx hx0 hB x y
  simpa only [hx0] using hB x y zero
