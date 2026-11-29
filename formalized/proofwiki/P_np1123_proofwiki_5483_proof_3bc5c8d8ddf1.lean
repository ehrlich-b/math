module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cayley's Theorem (Category Theory)\"", "url": "https://proofwiki.org/wiki/Cayley's_Theorem_(Category_Theory)"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-lu973ofj.lean"], "exit": 0}, "proof_sha256": "3bc5c8d8ddf15d7096fa7fb06ac5efca5b127f26ddcc66faead187a23f050750", "stored_at": "2026-11-24T16:00:56+00:00"}
-/

public section

/--
Let $\mathbf C$ be a [[Definition:Small Category|small category]].
Denote with $\mathbf{Set}$ the [[Definition:Category of Sets|category of sets]].
Then there exists a [[Definition:Category|category]] $\mathbf D$, subject to:
:$(1): \quad $ The objects of $\mathbf D$ are [[Definition:Set|sets]].
:$(2): \quad $ The morphisms of $\mathbf D$ are [[Definition:Mapping|mappings]].
:$(3): \quad \mathbf C \cong \mathbf D$, i.e. $\mathbf C$ and $\mathbf D$ are [[Definition:Isomorphic Categories|isomorphic]].
That is, $\mathbf C$ is [[Definition:Isomorphic Categories|isomorphic]] to a [[Definition:Subcategory|subcategory]] of $\mathbf{Set}$.

Citation: {"source": "ProofWiki, \"Cayley's Theorem (Category Theory)\"", "url": "https://proofwiki.org/wiki/Cayley's_Theorem_(Category_Theory)", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5483_e7fb88b44d : ∀ {C : Type u} [CategoryTheory.SmallCategory C], ∃ F : CategoryTheory.Functor C (Type u), ∀ X Y : C, Function.Injective (fun f : X ⟶ Y => F.map f) := by
  intro C _
  let F : CategoryTheory.Functor C (Type u) :=
    { obj := fun X => Σ Z : C, Z ⟶ X
      map := fun {X Y} (f : X ⟶ Y) =>
        TypeCat.ofHom (fun p : Σ Z : C, Z ⟶ X =>
          Sigma.mk p.1
            (CategoryTheory.CategoryStruct.comp (Y := X) (Z := Y) p.2 f))
      map_id := by
        intro X
        apply CategoryTheory.ConcreteCategory.hom_ext
        intro p
        cases p with
        | mk W q =>
          simp [TypeCat.ofHom]
      map_comp := by
        intro X Y Z f g
        apply CategoryTheory.ConcreteCategory.hom_ext
        intro p
        cases p with
        | mk W q =>
          simp [TypeCat.ofHom] }
  refine ⟨F, ?_⟩
  intro X Y f g h
  have hh : (Sigma.mk X f : Σ Z : C, Z ⟶ Y) = Sigma.mk X g := by
    simpa [F, TypeCat.ofHom] using
      congrArg (fun k : F.obj X ⟶ F.obj Y =>
        k (Sigma.mk X (CategoryTheory.CategoryStruct.id X))) h
  cases hh
  rfl
