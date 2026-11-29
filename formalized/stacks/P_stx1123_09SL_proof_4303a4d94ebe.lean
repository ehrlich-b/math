module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 09SL", "url": "https://stacks.math.columbia.edu/tag/09SL"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zee6dj6h.lean"], "exit": 0}, "proof_sha256": "4303a4d94ebe78c6e76f3451a9237ade4b3cfaa988a78a8e2e99b6e606b330d3", "stored_at": "2026-11-24T15:01:15+00:00"}
-/

public section

/--
Let $\mathcal{D}$ be a triangulated category. Let $E$ be an object
of $\mathcal{D}$. If $E$ is a classical generator of $\mathcal{D}$,
then $E$ is a generator.

Citation: {"source": "Stacks Project, Tag 09SL", "url": "https://stacks.math.columbia.edu/tag/09SL", "license": "GFDL-1.2"}
-/
theorem stx1123_09SL_73af0239e1 : ∀ (C : Type u) [CategoryTheory.Category C] [CategoryTheory.Limits.HasZeroObject C] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Preadditive C] [∀ n : ℤ, CategoryTheory.Functor.Additive (CategoryTheory.shiftFunctor C n)] [CategoryTheory.Pretriangulated C] [CategoryTheory.IsTriangulated C] (E : C), (CategoryTheory.ObjectProperty.singleton E).IsClassicalTriangulatedGenerator → ∀ X : C, (∀ n : ℤ, ∀ f : E ⟶ (CategoryTheory.shiftFunctor C n).obj X, f = 0) → CategoryTheory.Limits.IsZero X := by
  intro C _ _ _ _ _ _ _ E hgen X h
  let Q : CategoryTheory.ObjectProperty C :=
    (CategoryTheory.ObjectProperty.singleton X).shiftClosure ℤ
  have hE : CategoryTheory.ObjectProperty.singleton E ≤ Q.leftOrthogonal := by
    intro Y hY Z f hZ
    have hEY : E = Y := (CategoryTheory.ObjectProperty.singleton_iff E Y).mp hY
    subst Y
    rcases hZ with ⟨Y', n, i, hY'⟩
    have hXY : X = Y' := (CategoryTheory.ObjectProperty.singleton_iff X Y').mp hY'
    subst Y'
    have hi : f = CategoryTheory.CategoryStruct.comp
        (CategoryTheory.CategoryStruct.comp f i.hom) i.inv := by
      rw [CategoryTheory.Category.assoc, i.hom_inv_id]
      simp
    rw [hi, h n (CategoryTheory.CategoryStruct.comp f i.hom)]
    simp
  have hTri : Q.leftOrthogonal.IsTriangulated := inferInstance
  have hRetr : Q.leftOrthogonal.IsStableUnderRetracts := ⟨by
    intro A B r hB Z f hZ
    calc
      f = CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.id A) f := by simp
      _ = CategoryTheory.CategoryStruct.comp
          (CategoryTheory.CategoryStruct.comp r.i r.r) f := by rw [r.retract]
      _ = CategoryTheory.CategoryStruct.comp r.i
          (CategoryTheory.CategoryStruct.comp r.r f) := by rw [CategoryTheory.Category.assoc]
      _ = 0 := by
        rw [hB (CategoryTheory.CategoryStruct.comp r.r f) hZ]
        simp
  ⟩
  have hgen' : (CategoryTheory.ObjectProperty.singleton E).triangEnvelope = ⊤ := hgen
  have hall : (CategoryTheory.ObjectProperty.singleton E).triangEnvelope ≤ Q.leftOrthogonal :=
    (@CategoryTheory.ObjectProperty.triangEnvelope_le_iff C _ _ _ _ _ _
      (CategoryTheory.ObjectProperty.singleton E) Q.leftOrthogonal hRetr hTri).2 hE
  have htop_le : (⊤ : CategoryTheory.ObjectProperty C) ≤ Q.leftOrthogonal := by
    rw [← hgen']
    exact hall
  have hX : Q.leftOrthogonal X := htop_le X (by trivial)
  have hXQ : Q X :=
    CategoryTheory.ObjectProperty.le_shiftClosure
      (P := CategoryTheory.ObjectProperty.singleton X) X (by simp)
  have hid : CategoryTheory.CategoryStruct.id X = 0 :=
    (CategoryTheory.ObjectProperty.leftOrthogonal_iff (P := Q) X).mp hX
      (CategoryTheory.CategoryStruct.id X) hXQ
  exact CategoryTheory.Limits.IsZero.iff_id_eq_zero X |>.2 hid
