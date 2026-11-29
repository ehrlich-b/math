module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cardinal Product Equal to Maximum\"", "url": "https://proofwiki.org/wiki/Cardinal_Product_Equal_to_Maximum"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-bc6605fz.lean"], "exit": 0}, "proof_sha256": "b7aaeb182951ae739f7c7225288e3ff9e9b9cf337b49ce00a1ab738afedf5b62", "stored_at": "2026-11-24T15:01:09+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]] that are [[Definition:Set Equivalence|equinumerous]] to their [[Definition:Cardinal Number|cardinal number]].
Let $\left|{S}\right|$ denote the [[Definition:Cardinal Number|cardinal number]] of $S$.
Suppose $S$ is [[Definition:Infinite Set|infinite]].
Suppose $T > 0$.
Then:
:$\left|{S \times T}\right| = \max\left({\left|{S}\right|, \left|{T}\right| }\right)$

Citation: {"source": "ProofWiki, \"Cardinal Product Equal to Maximum\"", "url": "https://proofwiki.org/wiki/Cardinal_Product_Equal_to_Maximum", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5703_bc1470ac1d : ∀ (S T : Type) [Infinite S], 0 < Cardinal.mk T → Cardinal.mk (S × T) = max (Cardinal.mk S) (Cardinal.mk T) := by
  intro S T hS hT
  simpa [Cardinal.mk_prod] using
    (Cardinal.mul_eq_max_of_aleph0_le_left (Cardinal.aleph0_le_mk S) (ne_of_gt hT))
