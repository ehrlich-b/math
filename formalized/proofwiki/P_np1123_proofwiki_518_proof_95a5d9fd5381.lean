module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Normalizer is Subgroup\"", "url": "https://proofwiki.org/wiki/Normalizer_is_Subgroup"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-nxa9f9ub.lean"], "exit": 0}, "proof_sha256": "95a5d9fd5381005bc4fb584423225f91cd59e65ff021eb90ba09596159778410", "stored_at": "2026-11-24T16:00:56+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Group|group]].
The [[Definition:Normalizer|normalizer]] of a [[Definition:Subset|subset]] $S \subseteq G$ is a [[Definition:Subgroup|subgroup]] of $G$.
:$S \subseteq G \implies \map {N_G} S \le G$

Citation: {"source": "ProofWiki, \"Normalizer is Subgroup\"", "url": "https://proofwiki.org/wiki/Normalizer_is_Subgroup", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_518_7aa569fd83 : ∀ (G : Type*) [Group G] (S : Set G), ∃ H : Subgroup G, (H : Set G) = {g : G | ∀ x : G, x ∈ S ↔ g * x * g⁻¹ ∈ S} := by
  intro G _ S
  let H : Subgroup G := {
    carrier := {g : G | ∀ x : G, x ∈ S ↔ g * x * g⁻¹ ∈ S}
    one_mem' := by
      intro x
      simp
    mul_mem' := by
      intro a b ha hb x
      have h : a * (b * x * b⁻¹) * a⁻¹ = (a * b) * x * (a * b)⁻¹ := by
        group
      rw [← h]
      exact (hb x).trans (ha (b * x * b⁻¹))
    inv_mem' := by
      intro a ha x
      simpa [mul_assoc] using (ha (a⁻¹ * x * a)).symm
  }
  exact ⟨H, rfl⟩
