module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Inversion Mapping is Automorphism iff Group is Abelian\"", "url": "https://proofwiki.org/wiki/Inversion_Mapping_is_Automorphism_iff_Group_is_Abelian"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-cii9v5b5.lean"], "exit": 0}, "proof_sha256": "4f796e45feeb263235a10f29d32781ab0d24143fc5d1252e609b60eb777ac2fc", "stored_at": "2026-11-24T15:01:17+00:00"}
-/

public section

/--
Let $\struct {G, \circ}$ be a [[Definition:Group|group]].
Let $\iota: G \to G$ be the [[Definition:Inversion Mapping|inversion mapping]] on $G$, defined as:
:$\forall g \in G: \map \iota g = g^{-1}$
Then $\iota$ is an [[Definition:Group Automorphism|automorphism]] {{iff}} $G$ is [[Definition:Abelian Group|abelian]].

Citation: {"source": "ProofWiki, \"Inversion Mapping is Automorphism iff Group is Abelian\"", "url": "https://proofwiki.org/wiki/Inversion_Mapping_is_Automorphism_iff_Group_is_Abelian", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12891_fac933c261 : ∀ (G : Type*) [Group G], (∃ f : G ≃* G, ∀ g : G, f g = g⁻¹) ↔ ∀ x y : G, x * y = y * x := by
  intro G _
  constructor
  · rintro ⟨f, hf⟩ x y
    have hmul : (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
      calc
        (x * y)⁻¹ = f (x * y) := (hf _).symm
        _ = f x * f y := f.map_mul _ _
        _ = x⁻¹ * y⁻¹ := by rw [hf x, hf y]
    calc
      x * y = ((x * y)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (x⁻¹ * y⁻¹)⁻¹ := congrArg Inv.inv hmul
      _ = y * x := by rw [mul_inv_rev, inv_inv, inv_inv]
  · intro h
    let f : G →* G :=
      { toFun := fun x => x⁻¹
        map_one' := by simp
        map_mul' := by
          intro x y
          rw [mul_inv_rev]
          exact h y⁻¹ x⁻¹ }
    have hfbij : Function.Bijective f := by
      constructor
      · intro a b hab
        simpa [f] using congrArg Inv.inv hab
      · intro b
        exact ⟨b⁻¹, by simp [f]⟩
    refine ⟨MulEquiv.ofBijective f hfbij, ?_⟩
    intro g
    rfl
