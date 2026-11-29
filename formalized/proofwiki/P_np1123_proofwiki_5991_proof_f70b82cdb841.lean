module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Triangle Inequality/Complex Numbers\"", "url": "https://proofwiki.org/wiki/Triangle_Inequality/Complex_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-erhrlsaw.lean"], "exit": 0}, "proof_sha256": "f70b82cdb841eb2d1ec66d15be9ec7f22241a7f54b7a86a765dd0f8022987319", "stored_at": "2026-11-24T13:00:28+00:00"}
-/

public section

/--
Let $z_1, z_2 \in \C$ be [[Definition:Complex Number|complex numbers]].
Let $\cmod z$ denote the [[Definition:Modulus of Complex Number|modulus]] of $z$.
Then:
:$\cmod {z_1 + z_2} \le \cmod {z_1} + \cmod {z_2}$

Citation: {"source": "ProofWiki, \"Triangle Inequality/Complex Numbers\"", "url": "https://proofwiki.org/wiki/Triangle_Inequality/Complex_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5991_b0ad632dc2 : ∀ z₁ z₂ : ℂ, ‖z₁ + z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := fun z₁ z₂ => norm_add_le z₁ z₂
