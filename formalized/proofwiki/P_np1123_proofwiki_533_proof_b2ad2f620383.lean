module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ideals of Division Ring\"", "url": "https://proofwiki.org/wiki/Ideals_of_Division_Ring"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-v230dogq.lean"], "exit": 0}, "proof_sha256": "b2ad2f62038352d02872a4d191296fa65f1165e2cc7a1d7bb0aed73e8c6e41e0", "stored_at": "2026-11-24T16:01:14+00:00"}
-/

public section

/--
Let $\struct {R, +, \circ}$ be a [[Definition:Division Ring|division ring]] whose [[Definition:Ring Zero|zero]] is $0_R$.
The only [[Definition:Ideal of Ring|ideals]] of $\struct {R, +, \circ}$ are $\set {0_R}$ and $R$ itself.
That is, $\struct {R, +, \circ}$ has no non-[[Definition:Null Ideal|null]] [[Definition:Proper Ideal|proper ideals]].

Citation: {"source": "ProofWiki, \"Ideals of Division Ring\"", "url": "https://proofwiki.org/wiki/Ideals_of_Division_Ring", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_533_b049904c5f : ∀ (R : Type*) [DivisionRing R] (I : Ideal R), I = ⊥ ∨ I = ⊤ := by
  exact fun R _ I => I.eq_bot_or_top
