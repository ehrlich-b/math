module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Characteristic Subgroup of Normal Subgroup is Normal\"", "url": "https://proofwiki.org/wiki/Characteristic_Subgroup_of_Normal_Subgroup_is_Normal"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9hrffv5h.lean"], "exit": 0}, "proof_sha256": "3cf3597f7d2b6ac5514a17a5b43ba03f24a280cdf1c34ca065d7580dfb144fa2", "stored_at": "2026-11-24T12:00:42+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Group|group]].
Let $N\leq G$ be [[Definition:Normal Subgroup|normal]].
Let $H\leq N$ be [[Definition:Characteristic Subgroup|characteristic]].
Then $H$ is [[Definition:Normal Subgroup|normal]] in $G$.

Citation: {"source": "ProofWiki, \"Characteristic Subgroup of Normal Subgroup is Normal\"", "url": "https://proofwiki.org/wiki/Characteristic_Subgroup_of_Normal_Subgroup_is_Normal", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14378_d99c7f803e : ∀ {G : Type*} [Group G] (N : Subgroup G), N.Normal →
  ∀ (H : Subgroup G), H ≤ N →
    (∀ f : N ≃* N, (H.comap N.subtype).map f.toMonoidHom = H.comap N.subtype) →
      H.Normal := by
  intro G _ N hN H hHN hchar
  refine ⟨?_⟩
  intro x hx g
  let f : N ≃* N :=
    { toFun := fun y => ⟨g * y * g⁻¹, hN.conj_mem y y.property g⟩
      invFun := fun y => ⟨g⁻¹ * y * g, by
        simpa using hN.conj_mem y y.property g⁻¹⟩
      left_inv := by
        intro y
        apply Subtype.ext
        simp [mul_assoc]
      right_inv := by
        intro y
        apply Subtype.ext
        simp [mul_assoc]
      map_mul' := by
        intro y z
        apply Subtype.ext
        simp [mul_assoc] }
  let y : N := ⟨x, hHN hx⟩
  have hchar' : f y ∈ H.comap N.subtype := by
    rw [← hchar f]
    exact ⟨y, hx, rfl⟩
  change ((f y : N) : G) ∈ H at hchar'
  change g * x * g⁻¹ ∈ H
  simpa [f, y] using hchar'
