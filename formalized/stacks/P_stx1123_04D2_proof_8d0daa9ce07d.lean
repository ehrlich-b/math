module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 04D2", "url": "https://stacks.math.columbia.edu/tag/04D2"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-m8h_eq08.lean"], "exit": 0}, "proof_sha256": "8d0daa9ce07d61546e40e50492a2f7869aea441e76f25138dba95a59f60563ce", "stored_at": "2026-11-24T13:00:30+00:00"}
-/

public section

/--
Let $u : \mathcal{C} \to \mathcal{D}$ be a functor between categories.
For any object $U$ of $\mathcal{C}$ we have $u_ph_U = h_{u(U)}$.

Citation: {"source": "Stacks Project, Tag 04D2", "url": "https://stacks.math.columbia.edu/tag/04D2", "license": "GFDL-1.2"}
-/
theorem stx1123_04D2_e04fb7c8bc : ∀ {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D]
    (u : CategoryTheory.Functor C D) (U : C),
    Nonempty (CategoryTheory.Functor.leftKanExtension u.op
      (CategoryTheory.yoneda.obj U) ≅
      CategoryTheory.yoneda.obj (u.obj U)) := by
  intro C D _ _ u U
  have : CategoryTheory.Functor.HasLeftKanExtension u.op
      (CategoryTheory.yoneda.obj U) :=
    CategoryTheory.Functor.HasLeftKanExtension.mk
      (CategoryTheory.yoneda.obj (u.obj U)) (CategoryTheory.yonedaMap u U)
  exact ⟨CategoryTheory.Functor.leftKanExtensionUnique
    (CategoryTheory.Functor.leftKanExtension u.op (CategoryTheory.yoneda.obj U))
    (CategoryTheory.Functor.leftKanExtensionUnit u.op (CategoryTheory.yoneda.obj U))
    (CategoryTheory.yoneda.obj (u.obj U)) (CategoryTheory.yonedaMap u U)⟩
