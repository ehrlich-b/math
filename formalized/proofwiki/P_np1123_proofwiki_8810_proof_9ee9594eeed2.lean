module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Triangle Inequality/Complex Numbers/Corollary 1\"", "url": "https://proofwiki.org/wiki/Triangle_Inequality/Complex_Numbers/Corollary_1"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-cjo46cf5.lean"], "exit": 0}, "proof_sha256": "9ee9594eeed28af1f7cf7d121b9cc053924b0059f53f68db0c0b34f0fadeb0de", "stored_at": "2026-11-24T13:00:35+00:00"}
-/

public section

/--
Let $z_1, z_2 \in \C$ be [[Definition:Complex Number|complex numbers]].
Let $\cmod z$ be the [[Definition:Modulus of Complex Number|modulus]] of $z$.
Then:
: $\cmod {z_1 + z_2} \ge \cmod {z_1} - \cmod {z_2}$

Citation: {"source": "ProofWiki, \"Triangle Inequality/Complex Numbers/Corollary 1\"", "url": "https://proofwiki.org/wiki/Triangle_Inequality/Complex_Numbers/Corollary_1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8810_0ae9785e28 : ∀ z₁ z₂ : ℂ, ‖z₁ + z₂‖ ≥ ‖z₁‖ - ‖z₂‖ := by
  intro z₁ z₂
  change ‖z₁‖ - ‖z₂‖ ≤ ‖z₁ + z₂‖
  rw [sub_le_iff_le_add]
  simpa only [add_sub_cancel_right] using norm_sub_le (z₁ + z₂) z₂
