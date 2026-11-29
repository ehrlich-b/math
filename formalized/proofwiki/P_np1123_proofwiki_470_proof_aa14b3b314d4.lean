module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Centralizer of Ring Subset is Subring\"", "url": "https://proofwiki.org/wiki/Centralizer_of_Ring_Subset_is_Subring"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-0clwy5b6.lean"], "exit": 0}, "proof_sha256": "aa14b3b314d4bb2c9e5f047ea4fb6ee9c6ec0630c1b0ec7ac4a048e5ecdcdb50", "stored_at": "2026-11-24T16:01:04+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Subset|subset]] of a [[Definition:Ring (Abstract Algebra)|ring]] $\struct {R, +, \circ}$
Then $\map {C_R} S$, the [[Definition:Centralizer of Ring Subset|centralizer]] of $S$ in $R$, is a [[Definition:Subring|subring]] of $R$.

Citation: {"source": "ProofWiki, \"Centralizer of Ring Subset is Subring\"", "url": "https://proofwiki.org/wiki/Centralizer_of_Ring_Subset_is_Subring", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_470_4ad550eb9a : ∀ (R : Type*) [Ring R] (S : Set R), ∃ T : Subring R, ∀ x : R, x ∈ T ↔ ∀ y : R, y ∈ S → x * y = y * x := by
  intro R _ S
  refine ⟨Subring.centralizer S, fun x => ?_⟩
  rw [Subring.mem_centralizer_iff]
  constructor <;> intro h y hy <;> exact (h y hy).symm
