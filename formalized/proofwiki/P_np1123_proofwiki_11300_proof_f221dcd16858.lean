module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Tensor Product is Module\"", "url": "https://proofwiki.org/wiki/Tensor_Product_is_Module"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-1c8nj57t.lean"], "exit": 0}, "proof_sha256": "f221dcd168584b64fae276fc1a17f991ce2de922ce845abe239e1e21fb055c73", "stored_at": "2026-11-24T13:00:30+00:00"}
-/

public section

/--
Let $R$ be a [[Definition:Ring (Abstract Algebra)|ring]].
Let $M$ be a $R$-[[Definition:Right Module|right module]].
Let $N$ be a $R$-[[Definition:Left Module|left module]].
Then:
:$T = \displaystyle \bigoplus_{s \mathop \in M \mathop \times N} R s$
is a [[Definition:Left Module|left module]].

Citation: {"source": "ProofWiki, \"Tensor Product is Module\"", "url": "https://proofwiki.org/wiki/Tensor_Product_is_Module", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11300_b44fcce602 : ∀ (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module Rᵐᵒᵖ M] (N : Type*) [AddCommGroup N] [Module R N], Nonempty (Module R (DirectSum (M × N) (fun _ => R))) := by
  intros
  exact ⟨inferInstance⟩
