module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Element in Left Coset iff Product with Inverse in Subgroup\"", "url": "https://proofwiki.org/wiki/Element_in_Left_Coset_iff_Product_with_Inverse_in_Subgroup"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o03px3fe.lean"], "exit": 0}, "proof_sha256": "27d32da3f1ccc67d67dc0d2d4f9800ab77e192d2f91f35f86ea93609a124e9a0", "stored_at": "2026-11-24T13:00:34+00:00"}
-/

public section

/--
Let $y H$ denote the [[Definition:Left Coset|left coset]] of $H$ by $y$.
Then:
:$x \in y H \iff x^{-1} y \in H$

Citation: {"source": "ProofWiki, \"Element in Left Coset iff Product with Inverse in Subgroup\"", "url": "https://proofwiki.org/wiki/Element_in_Left_Coset_iff_Product_with_Inverse_in_Subgroup", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6945_e1a637b35a : ∀ {G : Type*} [Group G] (H : Subgroup G) (x y : G), x ∈ (fun h : G => y * h) '' (H : Set G) ↔ x⁻¹ * y ∈ H := by
  intro G _ H x y
  constructor
  · intro hx
    rcases (Set.mem_image (fun h : G => y * h) (H : Set G) x).mp hx with ⟨h, hh, rfl⟩
    simpa [mul_assoc] using H.inv_mem hh
  · intro hxy
    apply (Set.mem_image (fun h : G => y * h) (H : Set G) x).mpr
    refine ⟨y⁻¹ * x, ?_, ?_⟩
    · simpa [mul_inv_rev] using H.inv_mem hxy
    · simp
