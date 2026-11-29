module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ring is Commutative iff Opposite Ring is Itself\"", "url": "https://proofwiki.org/wiki/Ring_is_Commutative_iff_Opposite_Ring_is_Itself"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7xibg6su.lean"], "exit": 0}, "proof_sha256": "2f4706b27ef63112cdfe82b18e356fc0d3fe18249e95bb7724fbc2299fa11ce7", "stored_at": "2026-11-24T15:01:02+00:00"}
-/

public section

/--
Let $\struct {R, +, \times}$ be a [[Definition:Ring (Abstract Algebra)|ring]].
Let $\struct {R, +, *}$ be the [[Definition:Opposite Ring|opposite ring]] of $\struct {R, +, \times}$.
Then $\struct {R, +, \times}$ is a [[Definition:Commutative Ring|commutative ring]] {{iff}}:
:$\struct {R, +, \times} = \struct {R, +, *}$

Citation: {"source": "ProofWiki, \"Ring is Commutative iff Opposite Ring is Itself\"", "url": "https://proofwiki.org/wiki/Ring_is_Commutative_iff_Opposite_Ring_is_Itself", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18015_6e88297327 : ∀ (R : Type*) [Ring R],
    (∀ a b : R, a * b = b * a) ↔
      (fun a b : R => a * b) = (fun a b : R => b * a) := by
  intro R inst
  constructor
  · intro h
    funext a b
    exact h a b
  · intro h a b
    exact congrFun (congrFun h a) b
