module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"B-Algebra Identity: xy = 0 iff x = y\"", "url": "https://proofwiki.org/wiki/B-Algebra_Identity:_xy_=_0_iff_x_=_y"}
Model: gpt-6-luna
Run ID: chunk-1124-055918-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-hvsuewp5.lean"], "exit": 0}, "proof_sha256": "955709958b9579dc54ef0349c758bc504e9fc05ab9ca32816ed3c38ed33fc1ea", "stored_at": "2026-11-24T12:00:37+00:00"}
-/

public section

/--
Let $\left({X, \circ}\right)$ be a [[Definition:B-Algebra|$B$-algebra]].
Then:
:$\forall x,y \in X: x \circ y = 0 \iff x = y$

Citation: {"source": "ProofWiki, \"B-Algebra Identity: xy = 0 iff x = y\"", "url": "https://proofwiki.org/wiki/B-Algebra_Identity:_xy_=_0_iff_x_=_y", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5224_3464581803 : ∀ (X : Type*) (op : X → X → X) (zero : X),
    (∀ x : X, op x x = zero) →
    (∀ x : X, op x zero = x) →
    (∀ x y z : X, op (op x y) z = op x (op z (op zero y))) →
    ∀ x y : X, op x y = zero ↔ x = y := by
  intro X op zero hdiag hright hassoc x y
  constructor
  · intro hxy
    have hdouble : op zero (op zero y) = y := by
      simpa [hdiag, hright] using hassoc y y (op zero y)
    have hrecover : op (op x y) (op zero y) = x := by
      simpa [hdiag, hright] using hassoc x y (op zero y)
    have hyx : y = x := by
      calc
        y = op zero (op zero y) := hdouble.symm
        _ = op (op x y) (op zero y) := by rw [hxy]
        _ = x := hrecover
    exact hyx.symm
  · intro hxy
    rw [hxy]
    exact hdiag y
