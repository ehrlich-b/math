module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 096Y", "url": "https://stacks.math.columbia.edu/tag/096Y"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-nlfpz05f.lean"], "exit": 0}, "proof_sha256": "8fd90b4f723eaca3045500f4c9b74a000b3daf4edf1309c483050ab068112d8f", "stored_at": "2026-11-24T15:01:15+00:00"}
-/

public section

/--
Let $X = \Spec(A)$ as above. Given any finite stratification
$X = \coprod T_i$ by constructible subsets, there exists a finite
subset $E \subset A$ such that the stratification (\ref{equation-stratify})
refines $X = \coprod T_i$.

Citation: {"source": "Stacks Project, Tag 096Y", "url": "https://stacks.math.columbia.edu/tag/096Y", "license": "GFDL-1.2"}
-/
theorem stx1123_096Y_5a160a9756 : ∀ (A : Type*) [CommRing A] (ι : Type*) [Fintype ι]
    (T : ι → Set {P : Ideal A // P.IsPrime}),
    (∀ i, ∃ E : Finset A, ∃ U : Finset (Finset A),
      T i = {p | ∃ s ∈ U, s ⊆ E ∧
        (∀ a ∈ s, a ∈ p.1) ∧ (∀ a, a ∈ E → a ∉ s → a ∉ p.1)}) →
    (∀ i j, i ≠ j → ∀ p, ¬ (p ∈ T i ∧ p ∈ T j)) →
    (∀ p, ∃ i, p ∈ T i) →
    ∃ E : Finset A, ∀ s : Finset A, s ⊆ E →
      (∃ p : {P : Ideal A // P.IsPrime},
        (∀ a ∈ s, a ∈ p.1) ∧ (∀ a, a ∈ E → a ∉ s → a ∉ p.1)) →
      ∃ i, ∀ p : {P : Ideal A // P.IsPrime},
        (∀ a ∈ s, a ∈ p.1) → (∀ a, a ∈ E → a ∉ s → a ∉ p.1) → p ∈ T i := by
  classical
  intro A _ ι _ T hrepr hdisj hcover
  let Ei : ι → Finset A := fun i => Classical.choose (hrepr i)
  have hUexists (i : ι) : ∃ U : Finset (Finset A),
      T i = {p | ∃ s ∈ U, s ⊆ Ei i ∧
        (∀ a ∈ s, a ∈ p.1) ∧ (∀ a, a ∈ Ei i → a ∉ s → a ∉ p.1)} :=
    Classical.choose_spec (hrepr i)
  let Ui : ι → Finset (Finset A) := fun i => Classical.choose (hUexists i)
  have hrep (i : ι) : T i = {p | ∃ s ∈ Ui i, s ⊆ Ei i ∧
      (∀ a ∈ s, a ∈ p.1) ∧ (∀ a, a ∈ Ei i → a ∉ s → a ∉ p.1)} :=
    Classical.choose_spec (hUexists i)
  let E : Finset A := Finset.univ.sup Ei
  have hEiSub (i : ι) : Ei i ⊆ E := by
    intro a ha
    simp [E]
    exact ⟨i, ha⟩
  refine ⟨E, ?_⟩
  intro s hs hex
  obtain ⟨p₀, hp₀s, hp₀n⟩ := hex
  obtain ⟨i, hip₀⟩ := hcover p₀
  refine ⟨i, ?_⟩
  intro p hps hpn
  have hagree (a : A) (ha : a ∈ E) : (a ∈ p.1 ↔ a ∈ p₀.1) := by
    by_cases has : a ∈ s
    · exact ⟨fun _ => hp₀s a has, fun _ => hps a has⟩
    · exact ⟨fun hp => False.elim ((hpn a ha has) hp),
        fun hp₀ => False.elim ((hp₀n a ha has) hp₀)⟩
  rw [hrep i] at hip₀ ⊢
  obtain ⟨t, htU, htSub, htpos, htneg⟩ := hip₀
  refine ⟨t, htU, htSub, ?_, ?_⟩
  · intro a hat
    exact (hagree a (hEiSub i (htSub hat))).mpr (htpos a hat)
  · intro a haE hat
    exact fun hp => htneg a haE hat ((hagree a (hEiSub i haE)).mp hp)
