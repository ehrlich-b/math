module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ring of Polynomial Forms over Field is Vector Space/Corollary\"", "url": "https://proofwiki.org/wiki/Ring_of_Polynomial_Forms_over_Field_is_Vector_Space/Corollary"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-1j0i0w3q.lean"], "exit": 0}, "proof_sha256": "24060d36163dec2847a7436c2edeb465badf02a351013c38dd5efd2fa1485d7c", "stored_at": "2026-11-24T13:00:38+00:00"}
-/

public section

/--
Let $S \subseteq F \sqbrk X$ denote the [[Definition:Subset|subset]] of $F \sqbrk X$ defined as:
:$S = \set {\mathbf x \in F \sqbrk X: \map \deg {\mathbf x} < d}$
for some $d \in \Z_{>0}$.
Then $S$ is an [[Definition:Vector Space|vector space over $F$]].

Citation: {"source": "ProofWiki, \"Ring of Polynomial Forms over Field is Vector Space/Corollary\"", "url": "https://proofwiki.org/wiki/Ring_of_Polynomial_Forms_over_Field_is_Vector_Space/Corollary", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17364_77c8c55a23 : ∀ (F : Type*) [Field F] (d : ℤ), 0 < d → ∃ S : Submodule F (Polynomial F), ∀ p : Polynomial F, p ∈ S ↔ Polynomial.degree p < (Int.toNat d : WithBot ℕ) := by
  intro F _ d _
  exact ⟨Polynomial.degreeLT F d.toNat, fun p => Polynomial.mem_degreeLT⟩
