module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Right Operation All Elements Right Zeroes\"", "url": "https://proofwiki.org/wiki/Right_Operation_All_Elements_Right_Zeroes"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-t37yx3fn.lean"], "exit": 0}, "proof_sha256": "5abfc705421130ed861af2ca293a037fa04cde846243a229318876782c5a7b2d", "stored_at": "2026-11-24T16:01:04+00:00"}
-/

public section

/--
Let $\struct {S, \rightarrow}$ be an [[Definition:Algebraic Structure|algebraic structure]] in which the [[Definition:Binary Operation|operation]] $\rightarrow$ is the [[Definition:Right Operation|right operation]].
Then no matter what $S$ is, $\struct {S, \rightarrow}$ is a [[Definition:Semigroup|semigroup]] all of whose elements are [[Definition:Right Zero|right zeroes]].
Thus it can be seen that any [[Definition:Right Zero|right zero]] in a [[Definition:Semigroup|semigroup]] is not necessarily unique.

Citation: {"source": "ProofWiki, \"Right Operation All Elements Right Zeroes\"", "url": "https://proofwiki.org/wiki/Right_Operation_All_Elements_Right_Zeroes", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3988_2914759fd7 : ∀ (S : Type*) (op : S → S → S), (∀ x y, op x y = y) → (∀ x y z, op (op x y) z = op x (op y z)) ∧ (∀ x y, op x y = y) := by
  intro S op h
  constructor
  · intro x y z
    simp [h]
  · exact h
