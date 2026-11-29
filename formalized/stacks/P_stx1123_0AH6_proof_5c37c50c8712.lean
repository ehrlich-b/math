module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0AH6", "url": "https://stacks.math.columbia.edu/tag/0AH6"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-r85gvcg6.lean"], "exit": 0}, "proof_sha256": "5c37c50c8712444c1ad5321909e33f1f43df3d43bbdfbc144937634b43444a32", "stored_at": "2026-11-24T14:00:29+00:00"}
-/

public section

/--
Suppose given a commutative diagram of schemes
$$
\xymatrix{
X \ar[rr]_h \ar[rd]_f & & Y \ar[ld]^g \\
& S
}
$$
Assume
\begin{enumerate}
\item $X \to S$ is a universally closed (for example proper) morphism, and
\item $Y \to S$ is separated and locally of finite type.
\end{enumerate}
Then the scheme theoretic image $Z \subset Y$ of $h$
is proper over $S$ and $X \to Z$ is surjective.

Citation: {"source": "Stacks Project, Tag 0AH6", "url": "https://stacks.math.columbia.edu/tag/0AH6", "license": "GFDL-1.2"}
-/
theorem stx1123_0AH6_7326018d5e : ∀ {X Y S : AlgebraicGeometry.Scheme} (h : X ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S), CategoryTheory.CategoryStruct.comp h g = f → ∀ [AlgebraicGeometry.UniversallyClosed f] [AlgebraicGeometry.IsSeparated g] [AlgebraicGeometry.LocallyOfFiniteType g], AlgebraicGeometry.IsProper (CategoryTheory.CategoryStruct.comp h.imageι g) ∧ Function.Surjective h.toImage := by
  intro X Y S h f g hcomp hUC hSep hLft
  have : AlgebraicGeometry.UniversallyClosed
      (CategoryTheory.CategoryStruct.comp h g) := by
    rw [hcomp]
    exact hUC
  have : AlgebraicGeometry.UniversallyClosed h :=
    AlgebraicGeometry.UniversallyClosed.of_comp_of_isSeparated h g
  have : AlgebraicGeometry.UniversallyClosed h.toImage := inferInstance
  have : AlgebraicGeometry.Surjective h.toImage :=
    AlgebraicGeometry.surjective_of_isDominant_of_isClosed_range h.toImage
      (by simpa only [Set.image_univ] using h.toImage.isClosedMap _ isClosed_univ)
  refine ⟨?_, h.toImage.surjective⟩
  suffices AlgebraicGeometry.UniversallyClosed
      (CategoryTheory.CategoryStruct.comp h.imageι g) from ⟨⟩
  have : AlgebraicGeometry.UniversallyClosed
      (CategoryTheory.CategoryStruct.comp h.toImage
        (CategoryTheory.CategoryStruct.comp h.imageι g)) := by
    rw [AlgebraicGeometry.Scheme.Hom.toImage_imageι_assoc, hcomp]
    exact hUC
  exact AlgebraicGeometry.UniversallyClosed.of_comp_surjective h.toImage _
