module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ring of Polynomial Forms over Field is Vector Space\"", "url": "https://proofwiki.org/wiki/Ring_of_Polynomial_Forms_over_Field_is_Vector_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-gvm_vw45.lean"], "exit": 0}, "proof_sha256": "9fe78fbb0f685719dfb7f1c36b2e52529a44c4415d907556b2ed88be3b18e059", "stored_at": "2026-11-24T12:00:43+00:00"}
-/

public section

/--
Let $\struct {F, +, \times}$ be a [[Definition:Field (Abstract Algebra)|field]] whose [[Definition:Unity of Field|unity]] is $1_F$.
Let $F \sqbrk X$ be the [[Definition:Ring of Polynomials in Ring Element|ring of polynomials]] over $F$.
Then $F \sqbrk X$ is an [[Definition:Vector Space|vector space over $F$]].

Citation: {"source": "ProofWiki, \"Ring of Polynomial Forms over Field is Vector Space\"", "url": "https://proofwiki.org/wiki/Ring_of_Polynomial_Forms_over_Field_is_Vector_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17361_345362958d : ∀ (F : Type*) [Field F], Nonempty (Module F (Polynomial F)) := by intro F; exact ⟨inferInstance⟩
