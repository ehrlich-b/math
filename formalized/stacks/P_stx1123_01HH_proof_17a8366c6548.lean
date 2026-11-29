module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 01HH", "url": "https://stacks.math.columbia.edu/tag/01HH"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-267hjoqk.lean"], "exit": 0}, "proof_sha256": "17a8366c6548f16be27ae2b6dbc3c349a354f08043ee63020f848afc25a22f6b", "stored_at": "2026-11-24T15:01:14+00:00"}
-/

public section

/--
Let $f : X \to Y$ be an open immersion of
locally ringed spaces. Let $j : V = f(X) \to Y$
be the open subspace of $Y$ associated to the image of $f$.
There is a unique isomorphism $f' : X \cong V$ of
locally ringed spaces such that $f = j \circ f'$.

Citation: {"source": "Stacks Project, Tag 01HH", "url": "https://stacks.math.columbia.edu/tag/01HH", "license": "GFDL-1.2"}
-/
theorem stx1123_01HH_38c0313ee1 : ∀ {X Y V : AlgebraicGeometry.LocallyRingedSpace} (f : X ⟶ Y) (j : V ⟶ Y),
  AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion f →
  AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion j →
  Set.range f.base = Set.range j.base →
  ∃! (f' : X ≅ V), CategoryTheory.CategoryStruct.comp f'.hom j = f := by
  exact fun {X Y V} f j hf hj hrange => by
    let e : X ≅ V := by
      letI : AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion f := hf
      letI : AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion j := hj
      exact {
        hom := AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift j f (le_of_eq hrange)
        inv := AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift f j (le_of_eq hrange.symm)
        hom_inv_id := by
          rw [← CategoryTheory.cancel_mono f]
          simp [AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift_fac]
        inv_hom_id := by
          rw [← CategoryTheory.cancel_mono j]
          simp [AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift_fac]
      }
    refine ⟨e, ?_, ?_⟩
    · exact @AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift_fac _ _ _ j f hj
        (le_of_eq hrange)
    · intro e' he'
      apply CategoryTheory.Iso.ext
      exact @AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.lift_uniq _ _ _ j f hj
        (le_of_eq hrange) e'.hom he'
