module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Fortissimo Space is not Compact\"", "url": "https://proofwiki.org/wiki/Fortissimo_Space_is_not_Compact"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o7af_3xz.lean"], "exit": 0}, "proof_sha256": "ae05dcbf491a7044ed3026cc4f24251b9d31cff4fb2a558c463b3737ce5f1710", "stored_at": "2026-11-24T16:01:04+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau_p}$ be a [[Definition:Fortissimo Space|Fortissimo space]].
Then $T$ is not a [[Definition:Compact Topological Space|compact space]].

Citation: {"source": "ProofWiki, \"Fortissimo Space is not Compact\"", "url": "https://proofwiki.org/wiki/Fortissimo_Space_is_not_Compact", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3885_9891fe3186 : ∀ (S : Type*) [TopologicalSpace S], ¬ Set.Countable (Set.univ : Set S) → (∃ p : S, ∀ U : Set S, IsOpen U ↔ p ∉ U ∨ Set.Countable Uᶜ) → ¬ CompactSpace S := by
  intro S _ hunc htop hc
  obtain ⟨p, hp⟩ := htop
  have hS : Infinite S := by
    by_contra hS
    apply hunc
    exact (Set.finite_univ_iff.mpr (Finite.of_not_infinite hS)).countable
  let A : Set S := Set.univ \ {p}
  have hA : A.Infinite := by
    exact (Set.infinite_univ_iff.mpr hS).sdiff (Set.finite_singleton p)
  let e : ℕ ↪ A := hA.natEmbedding A
  let f : ℕ → S := fun n => (e n).val
  have hf_inj : Function.Injective f := by
    intro m n hmn
    exact e.injective (Subtype.ext hmn)
  have hf_ne : ∀ n, f n ≠ p := by
    intro n
    change (e n).val ≠ p
    have h := (e n).property
    change (e n).val ∈ Set.univ \ ({p} : Set S) at h
    have hnot : (e n).val ∉ ({p} : Set S) := by
      simpa only [Set.mem_sdiff, Set.mem_univ, true_and] using h
    simpa using hnot
  let C : Set S := Set.range f
  have hC : C.Countable := by
    exact Set.countable_range f
  let U : ULift (Option ℕ) → Set S := fun i =>
    match i.down with
    | none => Cᶜ
    | some n => {f n}
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    cases i with
    | up i =>
      cases i with
      | none =>
        apply (hp (U (ULift.up none))).2
        exact Or.inr (by simpa [U] using hC)
      | some n =>
        apply (hp (U (ULift.up (some n)))).2
        exact Or.inl (by simpa [U] using (Ne.symm (hf_ne n)))
  have hcov : (Set.univ : Set S) ⊆ ⋃ i, U i := by
    intro x _
    by_cases hx : x ∈ C
    · rcases hx with ⟨n, rfl⟩
      exact Set.mem_iUnion.2 ⟨ULift.up (some n), by simp [U]⟩
    · exact Set.mem_iUnion.2 ⟨ULift.up none, by simp [U, hx]⟩
  obtain ⟨t, ht⟩ := (isCompact_iff_finite_subcover.mp (show IsCompact (Set.univ : Set S) from hc.isCompact_univ)) U hU hcov
  let u : Finset ℕ := t.image fun i => i.down.getD 0
  obtain ⟨n, hnu⟩ := u.exists_notMem
  have hmiss : f n ∉ ⋃ i ∈ t, U i := by
    intro h
    rcases Set.mem_iUnion.mp h with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hit, hmem⟩
    cases i with
    | up i =>
      cases i with
      | none =>
        have hfC : f n ∈ C := ⟨n, rfl⟩
        have hnot : f n ∉ Cᶜ := by
          simp only [Set.mem_compl_iff]
          exact not_not.mpr hfC
        exact hnot (by simpa [U] using hmem)
      | some m =>
        have heq : f n = f m := by simpa [U] using hmem
        have hnm : n = m := hf_inj heq
        have hm : m ∈ u := by
          simpa [u] using (Finset.mem_image.mpr ⟨ULift.up (some m), hit, by simp⟩ :
            m ∈ t.image (fun i => i.down.getD 0))
        exact hnu (hnm ▸ hm)
  exact hmiss (ht (Set.mem_univ (f n)))
