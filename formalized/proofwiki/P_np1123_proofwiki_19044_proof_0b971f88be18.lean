module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Basis Test for Isolated Point\"", "url": "https://proofwiki.org/wiki/Basis_Test_for_Isolated_Point"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5ggzhipb.lean"], "exit": 0}, "proof_sha256": "0b971f88be185ef661437c2d030c655ebec6891178fe2f7196916e2edcaf6bcb", "stored_at": "2026-11-24T16:00:53+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Topological Space|topological space]].
Let $\BB$ be a [[Definition:Synthetic Basis|synthetic basis]] of $T$.
Let $H \subseteq S$.
Then $x \in H$ is an [[Definition:Isolated Point (Topology)|isolated point]] of $H$ {{iff}}:
:$\exists U \in \BB : U \cap H = \set x$

Citation: {"source": "ProofWiki, \"Basis Test for Isolated Point\"", "url": "https://proofwiki.org/wiki/Basis_Test_for_Isolated_Point", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_19044_f75555af62 : ∀ {S : Type*} [TopologicalSpace S] (B : Set (Set S)), TopologicalSpace.IsTopologicalBasis B → (H : Set S) → (x : S) → (hx : x ∈ H) → (IsOpen ({⟨x, hx⟩} : Set H) ↔ ∃ U ∈ B, U ∩ H = {x}) := by
  intro S _ B hB H x hx
  constructor
  · intro h
    obtain ⟨V, hV, hEq⟩ := isOpen_induced_iff.mp h
    have hxV : x ∈ V := by
      have hmem : (⟨x, hx⟩ : H) ∈ ({⟨x, hx⟩} : Set H) := Set.mem_singleton _
      rw [← hEq] at hmem
      exact hmem
    obtain ⟨U, hUB, hxU, hUV⟩ := hB.exists_subset_of_mem_open hxV hV
    refine ⟨U, hUB, ?_⟩
    ext y
    constructor
    · intro hy
      have hyV : y ∈ V := hUV hy.1
      have hmem : (⟨y, hy.2⟩ : H) ∈ ({⟨x, hx⟩} : Set H) := by
        rw [← hEq]
        exact hyV
      simpa using hmem
    · intro hy
      have : y = x := by simpa using hy
      subst y
      exact ⟨hxU, hx⟩
  · rintro ⟨U, hUB, hUI⟩
    apply isOpen_induced_iff.mpr
    refine ⟨U, hB.isOpen hUB, ?_⟩
    ext y
    constructor
    · intro hy
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      have hmem : (y : S) ∈ ({x} : Set S) := by
        rw [← hUI]
        exact ⟨hy, y.property⟩
      simpa using hmem
    · intro hy
      have hEqx : y = ⟨x, hx⟩ := Set.mem_singleton_iff.mp hy
      subst y
      have hxI : x ∈ U ∩ H := by simp [hUI]
      exact hxI.1
