module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0079", "url": "https://stacks.math.columbia.edu/tag/0079"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-uwi1dr3q.lean"], "exit": 0}, "proof_sha256": "524b7cb770843adfffc9ecb13a727fca1ff36493e235de566f8e295d66f5edac", "stored_at": "2026-11-24T14:00:35+00:00"}
-/

public section

/--
Let $\mathcal{F}$ be a sheaf of sets on the topological space $X$.
For every open $U \subset X$ the map
$$
\mathcal{F}(U)
\longrightarrow
\prod\nolimits_{x \in U} \mathcal{F}_x
$$
is injective.

Citation: {"source": "Stacks Project, Tag 0079", "url": "https://stacks.math.columbia.edu/tag/0079", "license": "GFDL-1.2"}
-/
theorem stx1123_0079_df0b688036 : ∀ (X : TopCat) (F : TopCat.Presheaf (Type _) X), F.IsSheaf → ∀ (U : TopologicalSpace.Opens X), Function.Injective (fun s : F.obj (Opposite.op U) => fun x : U => (F.germ U x x.property) s) := by
  intro X F hF U s t hst
  apply hF.section_ext
  intro x hx
  obtain ⟨W, hW, i₁, i₂, heq⟩ := F.germ_eq x hx hx s t (congrFun hst ⟨x, hx⟩)
  refine ⟨W, i₁.le, hW, ?_⟩
  simpa only [show i₁ = CategoryTheory.homOfLE i₁.le from Subsingleton.elim _ _,
    show i₂ = CategoryTheory.homOfLE i₁.le from Subsingleton.elim _ _] using heq
