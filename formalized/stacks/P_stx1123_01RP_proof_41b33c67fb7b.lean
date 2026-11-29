module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 01RP", "url": "https://stacks.math.columbia.edu/tag/01RP"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-53nv5g8u.lean"], "exit": 0}, "proof_sha256": "41b33c67fb7b76844e7d36c50944b9965ec79bf7d8fdc5eaca630dacbf5070c5", "stored_at": "2026-11-24T16:01:08+00:00"}
-/

public section

/--
Let $f : X \to Y$ be a morphism of schemes having finitely
many irreducible components. If $f$ is birational then
$f$ is dominant.

Citation: {"source": "Stacks Project, Tag 01RP", "url": "https://stacks.math.columbia.edu/tag/01RP", "license": "GFDL-1.2"}
-/
theorem stx1123_01RP_50da5005b1 : ∀ (X Y : AlgebraicGeometry.Scheme) (f : X ⟶ Y), (irreducibleComponents X).Finite → (irreducibleComponents Y).Finite → (∃ p : X.PartialIso Y, f.toRationalMap = p.toRationalMap) → AlgebraicGeometry.IsDominant f := by
  intro X Y f hX hY h
  obtain ⟨p, hp⟩ := h
  have hpdom : AlgebraicGeometry.IsDominant p.toPartialMap.hom := by
    dsimp [AlgebraicGeometry.Scheme.PartialIso.toPartialMap]
    have hIso : AlgebraicGeometry.IsDominant p.iso.hom := by infer_instance
    have hTarget : AlgebraicGeometry.IsDominant p.target.ι :=
      AlgebraicGeometry.Opens.isDominant_ι p.dense_target
    exact ⟨hTarget.denseRange.comp hIso.denseRange p.target.ι.continuous⟩
  have hprat : p.toRationalMap.IsDominant :=
    p.toPartialMap.isDominant_toRationalMap_iff.mpr hpdom
  have hfrat : f.toRationalMap.IsDominant := by
    rw [hp]
    exact hprat
  have hfdom : AlgebraicGeometry.IsDominant f.toPartialMap.hom :=
    f.toPartialMap.isDominant_toRationalMap_iff.mp hfrat
  exact @AlgebraicGeometry.IsDominant.of_comp _ _ _ (X.topIso.hom) f hfdom
