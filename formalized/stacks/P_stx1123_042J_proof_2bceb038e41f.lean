module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 042J", "url": "https://stacks.math.columbia.edu/tag/042J"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4clarwys.lean"], "exit": 0}, "proof_sha256": "2bceb038e41f9b46f8f5ee5cba360455c3f1a6d19509a7ea7a6405c272afaafa", "stored_at": "2026-11-24T16:00:59+00:00"}
-/

public section

/--
Let $\mathcal{C}$ be a category.
Let $p : \mathcal{S} \to \mathcal{C}$ be a category fibred in groupoids.
The following are equivalent:
\begin{enumerate}
\item $p : \mathcal{S} \to \mathcal{C}$ is a category fibred in setoids, and
\item the canonical $1$-morphism $\mathcal{I}_\mathcal{S} \to \mathcal{S}$,
see (\ref{equation-inertia-structure-map}), is an equivalence (of categories
over $\mathcal{C}$).
\end{enumerate}

Citation: {"source": "Stacks Project, Tag 042J", "url": "https://stacks.math.columbia.edu/tag/042J", "license": "GFDL-1.2"}
-/
theorem stx1123_042J_0ed9bd211b : ∀ (C S : Type*) [CategoryTheory.Category C] [CategoryTheory.Category S] (p : CategoryTheory.Functor S C) [CategoryTheory.Functor.IsFibered p], (∀ c : C, CategoryTheory.IsGroupoid (CategoryTheory.Functor.Fiber p c)) → ((∀ c : C, Quiver.IsThin (CategoryTheory.Functor.Fiber p c)) ↔ ∀ c : C, ∀ x : CategoryTheory.Functor.Fiber p c, ∀ f : Quiver.Hom x x, f = CategoryTheory.CategoryStruct.id x) := by
  intro C S _ _ p hp hGroup
  constructor
  · intro h c x f
    exact (h c x x).elim f _
  · intro h c
    let G : CategoryTheory.Groupoid (CategoryTheory.Functor.Fiber p c) :=
      @CategoryTheory.Groupoid.ofIsGroupoid _ _ (hGroup c)
    intro x y
    constructor
    intro f g
    have hloop : CategoryTheory.CategoryStruct.comp f (G.inv g) =
        CategoryTheory.CategoryStruct.id x := h c x _
    rw [← CategoryTheory.Category.comp_id f, ← G.inv_comp g,
      ← CategoryTheory.Category.assoc, hloop, CategoryTheory.Category.id_comp]
