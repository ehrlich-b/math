module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Normed Division Ring Completions are Isometric and Isomorphic/Lemma 1\"", "url": "https://proofwiki.org/wiki/Normed_Division_Ring_Completions_are_Isometric_and_Isomorphic/Lemma_1"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9j0b9c5x.lean"], "exit": 0}, "proof_sha256": "a99e2f8a261062b4b46a4daad0aa98f63ce8f55698766772c4bad4256ce7bfe0", "stored_at": "2026-11-24T17:00:44+00:00"}
-/

public section

/--
Let $\psi' = \phi_2 \circ \phi_1^{-1}:\phi_1 \paren R \to \phi_2 \paren R$ be the composition of $\phi_1^{-1}$ with $\phi_2$.
Then $\psi': \struct {\map {\phi_1} R, \norm {\, \cdot \,}_1 } \to \struct {\map {\phi_2} R, \norm {\, \cdot \,}_2 }$ is an [[Definition:Isometry (Metric Spaces)|isometric]] [[Definition:Isomorphism (Abstract Algebra)/Ring Isomorphism|ring isomorphism]].

Citation: {"source": "ProofWiki, \"Normed Division Ring Completions are Isometric and Isomorphic/Lemma 1\"", "url": "https://proofwiki.org/wiki/Normed_Division_Ring_Completions_are_Isometric_and_Isomorphic/Lemma_1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16494_790b76905f : (∀ {R A B : Type*} [NormedDivisionRing R] [NormedDivisionRing A] [NormedDivisionRing B] (φ₁ : R →+* A) (φ₂ : R →+* B), Isometry φ₁ → Isometry φ₂ → ∃ e : φ₁.range ≃+* φ₂.range, Isometry e ∧ ∀ r : R, e ⟨φ₁ r, ⟨r, rfl⟩⟩ = (⟨φ₂ r, ⟨r, rfl⟩⟩ : φ₂.range)) := by
  intro R A B _ _ _ φ₁ φ₂ h₁ h₂
  have hinj₁ : Function.Injective φ₁ := fun x y hxy =>
    edist_eq_zero.mp (by simpa [hxy] using (h₁ x y).symm)
  have hinj₂ : Function.Injective φ₂ := fun x y hxy =>
    edist_eq_zero.mp (by simpa [hxy] using (h₂ x y).symm)
  let E₁ : R ≃+* φ₁.range :=
    RingEquiv.ofBijective φ₁.rangeRestrict ⟨(fun x y h => hinj₁ (by
      simpa only [RingHom.coe_rangeRestrict] using congrArg Subtype.val h)), φ₁.rangeRestrict_surjective⟩
  let E₂ : R ≃+* φ₂.range :=
    RingEquiv.ofBijective φ₂.rangeRestrict ⟨(fun x y h => hinj₂ (by
      simpa only [RingHom.coe_rangeRestrict] using congrArg Subtype.val h)), φ₂.rangeRestrict_surjective⟩
  have eval (r : R) : (E₁.symm.trans E₂) ⟨φ₁ r, ⟨r, rfl⟩⟩ = ⟨φ₂ r, ⟨r, rfl⟩⟩ := by
    have hc : (⟨φ₁ r, ⟨r, rfl⟩⟩ : φ₁.range) = E₁ r := by
      apply Subtype.ext
      rfl
    rw [RingEquiv.trans_apply, hc]
    apply Subtype.ext
    calc
      ↑(E₂ (E₁.symm (E₁ r))) = ↑(E₂ r) := congrArg Subtype.val (congrArg E₂ (E₁.symm_apply_apply r))
      _ = φ₂ r := by
        change (φ₂.rangeRestrict r : φ₂.range) = φ₂ r
        simp
  refine ⟨E₁.symm.trans E₂, ?_, ?_⟩
  · intro x y
    rcases x.property with ⟨r, hr⟩
    rcases y.property with ⟨s, hs⟩
    have hx : x = ⟨φ₁ r, ⟨r, rfl⟩⟩ := Subtype.ext hr.symm
    have hy : y = ⟨φ₁ s, ⟨s, rfl⟩⟩ := Subtype.ext hs.symm
    rw [hx, hy, eval r, eval s]
    change edist (φ₂ r) (φ₂ s) = edist (φ₁ r) (φ₁ s)
    exact (h₂ r s).trans (h₁ r s).symm
  · exact eval
