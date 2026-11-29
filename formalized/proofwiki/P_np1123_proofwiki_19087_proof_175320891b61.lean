module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closed Ball is Closed/Normed Vector Space\"", "url": "https://proofwiki.org/wiki/Closed_Ball_is_Closed/Normed_Vector_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-h6ylupcs.lean"], "exit": 0}, "proof_sha256": "175320891b61898a4a74ea3dfb5f1fae1b68965d1e240833e835d4f76c4d8b2f", "stored_at": "2026-11-24T15:00:56+00:00"}
-/

public section

/--
Let $M = \struct {X, \norm {\, \cdot \,}}$ be a [[Definition:Normed Vector Space|normed vector space]].
Let $x \in X$.
Let $\epsilon \in \R_{> 0}$.
Let $\map {B_\epsilon^-} x$ be the [[Definition:Closed Ball in Normed Vector Space|closed $\epsilon$-ball]] of $x$ in $M$.
Then $\map {B_\epsilon^-} x$ is a [[Definition:Closed Set in Normed Vector Space|closed set]] of $M$.

Citation: {"source": "ProofWiki, \"Closed Ball is Closed/Normed Vector Space\"", "url": "https://proofwiki.org/wiki/Closed_Ball_is_Closed/Normed_Vector_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_19087_c57cb7ca14 : ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) (ε : ℝ), 0 < ε → IsClosed (Metric.closedBall x ε) := by
  intros
  exact Metric.isClosed_closedBall
