module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0588", "url": "https://stacks.math.columbia.edu/tag/0588"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mk7yyvos.lean"], "exit": 0}, "proof_sha256": "b37a4b95e63922c413e171761b0bb2c0bc731ffed48f0a7bc421eeacd1105a1d", "stored_at": "2026-11-24T15:01:14+00:00"}
-/

public section

/--
\begin{slogan}
Every nonzero module has a weakly associated prime.
\end{slogan}
Let $R$ be a ring. Let $M$ be an $R$-module. Then
$$
M = (0) \Leftrightarrow \text{WeakAss}(M) = \emptyset
$$

Citation: {"source": "Stacks Project, Tag 0588", "url": "https://stacks.math.columbia.edu/tag/0588", "license": "GFDL-1.2"}
-/
theorem stx1123_0588_4c09014b4a : ∀ (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M], Subsingleton M ↔ {p : Ideal R | p.IsPrime ∧ ∃ x : M, (∀ r : R, r • x = 0 → r ∈ p) ∧ ∀ q : Ideal R, q.IsPrime → (∀ r : R, r • x = 0 → r ∈ q) → q ≤ p → p ≤ q} = ∅ := by
  intro R _ M _ _
  classical
  constructor
  · intro h
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨hp, x, hx, _⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      have hp1 : (1 : R) ∈ p := hx 1 (by simp [hx0])
      exact hp.ne_top (p.eq_top_iff_one.mpr hp1)
    · exact False.elim
  · intro hempty
    have hz : ∀ z : M, z = 0 := by
      intro x
      by_contra hx
      let I : Ideal R := (⊥ : Submodule R M).colon ({x} : Set M)
      have hI : I ≠ ⊤ := by
        intro htop
        have hsub : ({x} : Set M) ⊆ (⊥ : Submodule R M) :=
          (Submodule.colon_eq_top_iff_subset).mp (by simpa [I] using htop)
        have hxbot : x ∈ (⊥ : Submodule R M) := hsub (by simp)
        exact hx (by simpa using hxbot)
      obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hI
      have hmem : p ∈ {p : Ideal R | p.IsPrime ∧
          ∃ x : M, (∀ r : R, r • x = 0 → r ∈ p) ∧
            ∀ q : Ideal R, q.IsPrime → (∀ r : R, r • x = 0 → r ∈ q) → q ≤ p → p ≤ q} := by
        refine ⟨hp.1.1, x, ?_, ?_⟩
        · intro r hr
          apply hp.1.2
          change r ∈ (⊥ : Submodule R M).colon ({x} : Set M)
          exact (Submodule.mem_colon_singleton).2 (by simpa using hr)
        · intro q hq hqx hqp
          apply hp.2
          · refine ⟨hq, ?_⟩
            intro r hr
            apply hqx r
            change r ∈ (⊥ : Submodule R M).colon ({x} : Set M) at hr
            have hr0 := (Submodule.mem_colon_singleton.mp hr)
            simpa using hr0
          · exact hqp
      simp [hempty] at hmem
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
