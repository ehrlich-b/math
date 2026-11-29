module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Properties of Norm on Division Ring/Norm of Quotient\"", "url": "https://proofwiki.org/wiki/Properties_of_Norm_on_Division_Ring/Norm_of_Quotient"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-aigz1dz5.lean"], "exit": 0}, "proof_sha256": "c1d997cc9750786800ca189d68703e634243bb76cd935685bc8dc3a8ab45be7d", "stored_at": "2026-11-24T15:01:00+00:00"}
-/

public section

/--
:$y \ne 0_R \implies \norm{xy^{-1}} = \norm{y^{-1}x} = \dfrac {\norm{x}}{\norm{y}}$

Citation: {"source": "ProofWiki, \"Properties of Norm on Division Ring/Norm of Quotient\"", "url": "https://proofwiki.org/wiki/Properties_of_Norm_on_Division_Ring/Norm_of_Quotient", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16723_98cb9e18a0 : ∀ {R : Type*} [NormedDivisionRing R] (x y : R), y ≠ 0 → ‖x * y⁻¹‖ = ‖y⁻¹ * x‖ ∧ ‖y⁻¹ * x‖ = ‖x‖ / ‖y‖ := by
  intro R inst x y hy
  constructor <;> simp [norm_mul, norm_inv, div_eq_mul_inv, mul_comm]
