module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0G2Y", "url": "https://stacks.math.columbia.edu/tag/0G2Y"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-1bwtbq9q.lean"], "exit": 0}, "proof_sha256": "a8b1c518e90e82b5b01d5b4143e21ff8b998decd2971ab033d96159c500d6ba5", "stored_at": "2026-11-24T15:01:15+00:00"}
-/

public section

/--
Let $X$ be a topological space and suppose $X = \bigcup_{i = 1, \ldots, n} X_i$
where each $X_i$ is an irreducible closed subset of $X$ and no $X_i$
is contained in the union of the other members.  Then each $X_i$ is an
irreducible component of $X$ and each irreducible component of $X$
is one of the $X_i$.

Citation: {"source": "Stacks Project, Tag 0G2Y", "url": "https://stacks.math.columbia.edu/tag/0G2Y", "license": "GFDL-1.2"}
-/
theorem stx1123_0G2Y_7a08fa3b20 : ∀ {X : Type*} [TopologicalSpace X] (n : ℕ) (Xᵢ : Fin n → Set X),
      (⋃ i, Xᵢ i) = Set.univ →
      (∀ i, IsClosed (Xᵢ i) ∧ IsIrreducible (Xᵢ i)) →
      (∀ i, ¬ Xᵢ i ⊆ ⋃ j, if j ≠ i then Xᵢ j else ∅) →
      (∀ i, IsClosed (Xᵢ i) ∧ IsIrreducible (Xᵢ i) ∧
        ∀ s : Set X, IsClosed s → IsIrreducible s → Xᵢ i ⊆ s → s ⊆ Xᵢ i) ∧
      (∀ s : Set X, IsClosed s → IsIrreducible s →
        (∀ t : Set X, IsClosed t → IsIrreducible t → s ⊆ t → t ⊆ s) →
        ∃ i, s = Xᵢ i) := by
  intro X inst n Xᵢ hcover hXi hminimal
  have hcover' : ∀ x : X, ∃ i : Fin n, x ∈ Xᵢ i := by
    intro x
    have hx : x ∈ (⋃ i, Xᵢ i) := by rw [hcover]; simp
    simpa only [Set.mem_iUnion] using hx
  have finite_cover (s : Set X) (hs : IsIrreducible s) : ∃ i, s ⊆ Xᵢ i := by
    have hsub : s ⊆ ⋃₀ (Finset.univ.image Xᵢ : Finset (Set X)) := by
      intro x hx
      obtain ⟨i, hxi⟩ := hcover' x
      exact Set.mem_sUnion.mpr ⟨Xᵢ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hxi⟩
    obtain ⟨z, hz, hsz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hs)
      (Finset.univ.image Xᵢ : Finset (Set X))
      (by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact (hXi i).1)
      hsub
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨i, hsz⟩
  constructor
  · intro i
    refine ⟨(hXi i).1, (hXi i).2, ?_⟩
    intro s hsc hs hsub
    obtain ⟨j, hsj⟩ := finite_cover s hs
    by_cases hji : j = i
    · simpa [hji] using hsj
    · exfalso
      apply hminimal i
      intro x hx
      exact Set.mem_iUnion.mpr ⟨j, by simpa [hji] using hsj (hsub hx)⟩
  · intro s hsc hs hmax
    obtain ⟨i, hsi⟩ := finite_cover s hs
    have his : Xᵢ i ⊆ s := hmax (Xᵢ i) (hXi i).1 (hXi i).2 hsi
    exact ⟨i, hsi.antisymm his⟩
