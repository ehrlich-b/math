module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 038F", "url": "https://stacks.math.columbia.edu/tag/038F"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-pecd6qbx.lean"], "exit": 0}, "proof_sha256": "9040017fec030197c150d90d7c5722454ce431fb32e7b9833ab1ed2f48e2731e", "stored_at": "2026-11-24T15:01:21+00:00"}
-/

public section

/--
Let $k$ be a field.
Let $X$, $Y$ be schemes over $k$.
Assume $X$ is geometrically irreducible over $k$.
Then the projection morphism
$$
p : X \times_k Y \longrightarrow Y
$$
induces a bijection between irreducible components.

Citation: {"source": "Stacks Project, Tag 038F", "url": "https://stacks.math.columbia.edu/tag/038F", "license": "GFDL-1.2"}
-/
theorem stx1123_038F_8406571e8a : ∀ (k : Type*) [Field k] (X Y : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) (g : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of k)) [AlgebraicGeometry.GeometricallyIrreducible f], let P : AlgebraicGeometry.Scheme := CategoryTheory.Limits.pullback f g; Set.BijOn (fun Z => CategoryTheory.Limits.pullback.snd f g '' Z) (irreducibleComponents P) (irreducibleComponents Y) := by
  intro k _ X Y f g hfg
  let P : AlgebraicGeometry.Scheme := CategoryTheory.Limits.pullback f g
  let h := (CategoryTheory.Limits.pullback.snd f g).irreducibleComponentsEquiv
    (CategoryTheory.Limits.pullback.snd f g).isOpenMap
  have hm (Z : irreducibleComponents P) :
      ((h Z : irreducibleComponents Y) : Set Y) =
        CategoryTheory.Limits.pullback.snd f g '' (Z : Set P) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro Z hZ
    simpa only [hm] using (h ⟨Z, hZ⟩).property
  · intro Z hZ W hW heq
    have he : h ⟨Z, hZ⟩ = h ⟨W, hW⟩ := by
      apply Subtype.ext
      simpa only [hm] using heq
    exact congrArg Subtype.val (h.injective he)
  · intro V hV
    let v : irreducibleComponents Y := ⟨V, hV⟩
    refine ⟨h.symm v, (h.symm v).property, ?_⟩
    simpa only [hm] using congrArg (fun z : irreducibleComponents Y => (z : Set Y))
      (h.apply_symm_apply v)
