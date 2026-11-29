module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 03O3", "url": "https://stacks.math.columbia.edu/tag/03O3"}
Model: gpt-6-luna
Run ID: chunk-1124-082513-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-i1ixo854.lean"], "exit": 0}, "proof_sha256": "0234292c14fadc1e07a263535277d7e74a251fd7b133f80bb94fc7b37eafff99", "stored_at": "2026-11-24T14:00:36+00:00"}
-/

public section

/--
Any representable presheaf on $\Sch/S$ satisfies the
sheaf condition for the fpqc topology.

Citation: {"source": "Stacks Project, Tag 03O3", "url": "https://stacks.math.columbia.edu/tag/03O3", "license": "GFDL-1.2"}
-/
theorem stx1123_03O3_1e1aa62838 : ∀ (S : AlgebraicGeometry.Scheme)
    (X : CategoryTheory.Over S),
    CategoryTheory.Presheaf.IsSheaf (AlgebraicGeometry.Scheme.fpqcTopology.over S)
      (CategoryTheory.yoneda.obj X) := by
  intro S X
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  exact CategoryTheory.GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
    (CategoryTheory.yoneda.obj X)
