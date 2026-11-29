module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Basis has Subset Basis of Cardinality equal to Weight of Space\"", "url": "https://proofwiki.org/wiki/Basis_has_Subset_Basis_of_Cardinality_equal_to_Weight_of_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-jwj2luhn.lean"], "exit": 0}, "proof_sha256": "ac77b366c451e99164b2437b69843dd0309a2108ae9451efd21d81cee5a67666", "stored_at": "2026-11-24T15:00:54+00:00"}
-/

public section

/--
Let $T = \struct {X, \tau}$ be a [[Definition:Topological Space|topological space]].
Let $\BB$ be a [[Definition:Analytic Basis|basis]] of $T$.
Then there exists a [[Definition:Analytic Basis|basis]] $\BB_0$ of $T$ such that
:$\BB_0 \subseteq \BB$ and $\card {\BB_0} = \map w T$
where:
:$\card {\BB_0}$ denotes the [[Definition:Cardinality|cardinality]] of $\BB_0$
:$\map w T$ denotes the [[Definition:Weight of Topological Space|weight]] of $T$.

Citation: {"source": "ProofWiki, \"Basis has Subset Basis of Cardinality equal to Weight of Space\"", "url": "https://proofwiki.org/wiki/Basis_has_Subset_Basis_of_Cardinality_equal_to_Weight_of_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11375_bb7563b45b : ∀ {X : Type u} [TopologicalSpace X] (B : Set (Set X)), TopologicalSpace.IsTopologicalBasis B → ∃ B₀ : Set (Set X), TopologicalSpace.IsTopologicalBasis B₀ ∧ B₀ ⊆ B ∧ Cardinal.mk B₀ = sInf {c : Cardinal | ∃ C : Set (Set X), TopologicalSpace.IsTopologicalBasis C ∧ c = Cardinal.mk C} := by
  classical
  intro X t B hB
  let S : Set Cardinal := {c | ∃ C : Set (Set X), TopologicalSpace.IsTopologicalBasis C ∧ c = Cardinal.mk C}
  have hS : S.Nonempty := ⟨Cardinal.mk B, B, hB, rfl⟩
  obtain ⟨C, hC, hcard⟩ : ∃ C : Set (Set X), TopologicalSpace.IsTopologicalBasis C ∧ sInf S = Cardinal.mk C := csInf_mem hS
  by_cases hcinf : Cardinal.aleph0 ≤ Cardinal.mk C
  · let P : Set (C × C) := {p | ∃ b ∈ B, (p.2 : Set X) ⊆ b ∧ b ⊆ (p.1 : Set X)}
    let f : P → Set X := fun p => Classical.choose p.2
    have hf (p : P) : f p ∈ B ∧ (p.1.2.1 : Set X) ⊆ f p ∧ f p ⊆ (p.1.1.1 : Set X) :=
      Classical.choose_spec p.2
    let D : Set (Set X) := Set.range f
    have hDopen : ∀ U ∈ D, IsOpen U := by
      rintro U ⟨p, rfl⟩
      exact hB.isOpen (hf p).1
    have hDnhds : ∀ x U, x ∈ U → IsOpen U → ∃ V ∈ D, x ∈ V ∧ V ⊆ U := by
      intro x U hx hU
      obtain ⟨c, hc, hxc, hcU⟩ := hC.isOpen_iff.mp hU x hx
      obtain ⟨b, hb, hxb, hbC⟩ := hB.isOpen_iff.mp (hC.isOpen hc) x hxc
      obtain ⟨d, hd, hxd, hdB⟩ := hC.isOpen_iff.mp (hB.isOpen hb) x hxb
      let p : C × C := (⟨c, hc⟩, ⟨d, hd⟩)
      have hp : p ∈ P := ⟨b, hb, hdB, hbC⟩
      let q : P := ⟨p, hp⟩
      refine ⟨f q, Set.mem_range_self q, ?_, ?_⟩
      · exact (hf q).2.1 hxd
      · exact (hf q).2.2.trans hcU
    have hD : TopologicalSpace.IsTopologicalBasis D :=
      TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hDopen hDnhds
    have hDsub : D ⊆ B := by
      rintro U ⟨p, rfl⟩
      exact (hf p).1
    have hDle : Cardinal.mk D ≤ Cardinal.mk C := by
      calc
        Cardinal.mk D ≤ Cardinal.mk P := by
          dsimp [D]
          exact Cardinal.mk_range_le
        _ ≤ Cardinal.mk (C × C) := by
          calc
            Cardinal.mk P ≤ Cardinal.mk (Set.univ : Set (C × C)) :=
              Cardinal.mk_le_mk_of_subset (Set.subset_univ _)
            _ = Cardinal.mk (C × C) := by simp
        _ = Cardinal.mk C := by
          rw [Cardinal.mk_prod]
          simpa only [Cardinal.lift_id] using Cardinal.mul_eq_self hcinf
    have hDcard : Cardinal.mk D = sInf S := by
      apply le_antisymm
      · exact hDle.trans hcard.symm.le
      · exact csInf_le' ⟨D, hD, rfl⟩
    refine ⟨D, hD, hDsub, ?_⟩
    simpa [S] using hDcard
  · have hCfinite : Finite C := Cardinal.lt_aleph0_iff_finite.mp (lt_of_not_ge hcinf)
    have hCfin : C.Finite := Set.finite_coe_iff.mpr hCfinite
    let N : X → Set X := fun x => ⋂₀ {V : Set X | V ∈ C ∧ x ∈ V}
    have hNfamily (x : X) : ({V : Set X | V ∈ C ∧ x ∈ V} : Set (Set X)).Finite :=
      hCfin.subset (by intro V hV; exact hV.1)
    have hNopen (x : X) : IsOpen (N x) := by
      apply (hNfamily x).isOpen_sInter
      intro V hV
      exact hC.isOpen hV.1
    have hNself (x : X) : x ∈ N x := by
      change ∀ V ∈ {V : Set X | V ∈ C ∧ x ∈ V}, x ∈ V
      intro V hV
      exact hV.2
    have hNsubset (x : X) {U : Set X} (hU : IsOpen U) (hx : x ∈ U) : N x ⊆ U := by
      obtain ⟨c, hc, hxc, hcU⟩ := hC.isOpen_iff.mp hU x hx
      intro y hy
      change ∀ V ∈ {V : Set X | V ∈ C ∧ x ∈ V}, y ∈ V at hy
      exact hcU (hy c ⟨hc, hxc⟩)
    have hNC (x : X) : N x ∈ C := by
      obtain ⟨c, hc, hxc, hcN⟩ := hC.isOpen_iff.mp (hNopen x) x (hNself x)
      have hNc : N x ⊆ c := hNsubset x (hC.isOpen hc) hxc
      have heq : c = N x := Set.Subset.antisymm hcN hNc
      simpa [heq] using hc
    have hNB (x : X) : N x ∈ B := by
      obtain ⟨b, hb, hxb, hbN⟩ := hB.isOpen_iff.mp (hNopen x) x (hNself x)
      have hNb : N x ⊆ b := hNsubset x (hB.isOpen hb) hxb
      have heq : b = N x := Set.Subset.antisymm hbN hNb
      simpa [heq] using hb
    let D : Set (Set X) := Set.range N
    have hDopen : ∀ U ∈ D, IsOpen U := by
      rintro U ⟨x, rfl⟩
      exact hNopen x
    have hDnhds : ∀ x U, x ∈ U → IsOpen U → ∃ V ∈ D, x ∈ V ∧ V ⊆ U := by
      intro x U hx hU
      exact ⟨N x, Set.mem_range_self x, hNself x, hNsubset x hU hx⟩
    have hD : TopologicalSpace.IsTopologicalBasis D :=
      TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hDopen hDnhds
    have hDsub : D ⊆ B := by
      rintro U ⟨x, rfl⟩
      exact hNB x
    have hDC : D ⊆ C := by
      rintro U ⟨x, rfl⟩
      exact hNC x
    have hDle : Cardinal.mk D ≤ Cardinal.mk C := Cardinal.mk_le_mk_of_subset hDC
    have hDcard : Cardinal.mk D = sInf S := by
      apply le_antisymm
      · exact hDle.trans hcard.symm.le
      · exact csInf_le' ⟨D, hD, rfl⟩
    refine ⟨D, hD, hDsub, ?_⟩
    simpa [S] using hDcard
