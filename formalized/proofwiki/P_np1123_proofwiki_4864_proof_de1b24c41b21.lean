module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ideal is Additive Normal Subgroup\"", "url": "https://proofwiki.org/wiki/Ideal_is_Additive_Normal_Subgroup"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-k_9vu7xg.lean"], "exit": 0}, "proof_sha256": "de1b24c41b21ea84c7986d7c6702a9a969c5c98f26ccdfa10d9fe4e601543713", "stored_at": "2026-11-24T14:00:38+00:00"}
-/

public section

/--
Let $\left({R, +, \circ}\right)$ be a [[Definition:Ring (Abstract Algebra)|ring]].
Let $J$ be an [[Definition:Ideal of Ring|ideal]] of $R$.
Then $\left({J, +}\right)$ is a [[Definition:Normal Subgroup|normal subgroup]] of $\left({R, +}\right)$.

Citation: {"source": "ProofWiki, \"Ideal is Additive Normal Subgroup\"", "url": "https://proofwiki.org/wiki/Ideal_is_Additive_Normal_Subgroup", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4864_fa12abea20 : ∀ (R : Type*) [Ring R] (J : Ideal R), J.toAddSubgroup.Normal := by
  intros
  infer_instance
