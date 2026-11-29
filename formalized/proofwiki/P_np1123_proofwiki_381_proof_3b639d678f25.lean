module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Homomorphism to Group Preserves Identity\"", "url": "https://proofwiki.org/wiki/Homomorphism_to_Group_Preserves_Identity"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-x8mri1q7.lean"], "exit": 0}, "proof_sha256": "3b639d678f25af0560a994e2d39d3b6cf27a9d0e7e8477318dd656fce7e73e20", "stored_at": "2026-11-24T12:00:35+00:00"}
-/

public section

/--
Let $\struct {S, \circ}$ be an [[Definition:Algebraic Structure|algebraic structure]].
Let $\struct {T, *}$ be a [[Definition:Group|group]].
Let $\phi: \struct {S, \circ} \to \struct {T, *}$ be a [[Definition:Homomorphism (Abstract Algebra)|homomorphism]].
Let $\struct {S, \circ}$ have an [[Definition:Identity Element|identity]] $e_S$.
Then:
:$\map \phi {e_S} = e_T$

Citation: {"source": "ProofWiki, \"Homomorphism to Group Preserves Identity\"", "url": "https://proofwiki.org/wiki/Homomorphism_to_Group_Preserves_Identity", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_381_9b7adef009 : ∀ (S : Type*) (T : Type*) [MulOneClass S] [Group T] (φ : S →ₙ* T), φ (1 : S) = (1 : T) := by
  intro S T _ _ φ
  have h : φ (1 : S) = φ (1 : S) * φ (1 : S) := by
    simpa using φ.map_mul (1 : S) (1 : S)
  calc
    φ 1 = (φ 1)⁻¹ * (φ 1 * φ 1) := by simp
    _ = (φ 1)⁻¹ * φ 1 := (congrArg (fun x : T => (φ 1)⁻¹ * x) h).symm
    _ = 1 := by simp
