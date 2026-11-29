module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Mapping Preserves Finite and Directed Suprema\"", "url": "https://proofwiki.org/wiki/Mapping_Preserves_Finite_and_Directed_Suprema"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8ancnd8j.lean"], "exit": 0}, "proof_sha256": "def04a156390252481000db42659d64ca3623de9e7126c3088007c711dbbee21", "stored_at": "2026-11-24T12:00:32+00:00"}
-/

public section

/--
Let $\left({S_1, \preceq_1}\right)$, $\left({S_2, \preceq_2}\right)$ be [[Definition:Join Semilattice|join semilattices]].
Let $f: S_1 \to S_2$ be a [[Definition:Mapping|mapping]].
Let $f$ [[Definition:Mapping Preserves Supremum/Finite|preserve finite suprema]] and [[Definition:Mapping Preserves Supremum/Directed|preserve directed suprema]].
Then $f$ also [[Definition:Mapping Preserves Supremum/All|preserves all suprema]]

Citation: {"source": "ProofWiki, \"Mapping Preserves Finite and Directed Suprema\"", "url": "https://proofwiki.org/wiki/Mapping_Preserves_Finite_and_Directed_Suprema", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11928_131b04960a : ∀ {α : Type*} {β : Type*}
    [SemilatticeSup α] [SemilatticeSup β] (f : α → β),
    (∀ (s : Set α) (a : α), s.Finite → IsLUB s a → IsLUB (f '' s) (f a)) →
    (∀ (s : Set α) (a : α), s.Nonempty → DirectedOn (· ≤ ·) s →
      IsLUB s a → IsLUB (f '' s) (f a)) →
    ∀ (s : Set α) (a : α), IsLUB s a → IsLUB (f '' s) (f a) := by
  intro α β _ _ f hfinite hdirected s a h
  classical
  by_cases hs : s.Finite
  · exact hfinite s a hs h
  · have hne : s.Nonempty := by
      by_contra hn
      apply hs
      have hempty : s = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        exact hn ⟨x, hx⟩
      rw [hempty]
      exact Set.finite_empty
    let t : Set α := {b | ∃ u : Finset α, ∃ hu : u.Nonempty,
      (∀ x ∈ u, x ∈ s) ∧ u.sup' hu id = b}
    have htne : t.Nonempty := by
      rcases hne with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change ∃ u : Finset α, ∃ hu : u.Nonempty,
        (∀ y ∈ u, y ∈ s) ∧ u.sup' hu id = x
      refine ⟨{x}, Finset.singleton_nonempty x, ?_, ?_⟩
      · intro y hy
        have hyx : y = x := by simpa using hy
        rw [hyx]
        exact hx
      · simp [Finset.sup'_singleton]
    have htdir : DirectedOn (· ≤ ·) t := by
      intro x hx y hy
      change ∃ u : Finset α, ∃ hu : u.Nonempty,
        (∀ z ∈ u, z ∈ s) ∧ u.sup' hu id = x at hx
      change ∃ v : Finset α, ∃ hv : v.Nonempty,
        (∀ z ∈ v, z ∈ s) ∧ v.sup' hv id = y at hy
      rcases hx with ⟨u, hu, hus, rfl⟩
      rcases hy with ⟨v, hv, hvs, rfl⟩
      let w := u ∪ v
      have hw : w.Nonempty := hu.mono (Finset.subset_union_left)
      refine ⟨w.sup' hw id, ?_, ?_, ?_⟩
      · change ∃ q : Finset α, ∃ hq : q.Nonempty,
          (∀ z ∈ q, z ∈ s) ∧ q.sup' hq id = w.sup' hw id
        exact ⟨w, hw, by
          intro z hz
          rcases Finset.mem_union.mp hz with hz | hz
          · exact hus z hz
          · exact hvs z hz, rfl⟩
      · rw [Finset.sup'_union hu hv id]
        exact le_sup_left
      · rw [Finset.sup'_union hu hv id]
        exact le_sup_right
    have htlub : IsLUB t a := by
      refine ⟨?_, ?_⟩
      · intro b hb
        change ∃ u : Finset α, ∃ hu : u.Nonempty,
          (∀ x ∈ u, x ∈ s) ∧ u.sup' hu id = b at hb
        rcases hb with ⟨u, hu, hus, rfl⟩
        exact Finset.sup'_le hu id (fun x hx => h.1 (hus x hx))
      · intro b hb
        apply h.2
        intro x hx
        have hxt : x ∈ t := by
          change ∃ u : Finset α, ∃ hu : u.Nonempty,
            (∀ y ∈ u, y ∈ s) ∧ u.sup' hu id = x
          refine ⟨{x}, Finset.singleton_nonempty x, ?_, ?_⟩
          · intro y hy
            have hyx : y = x := by simpa using hy
            rw [hyx]
            exact hx
          · simp [Finset.sup'_singleton]
        exact hb hxt
    have himage : IsLUB (f '' t) (f a) := hdirected t a htne htdir htlub
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases (Set.mem_image f s q).1 hq with ⟨x, hx, rfl⟩
      have hxt : x ∈ t := by
        change ∃ u : Finset α, ∃ hu : u.Nonempty,
          (∀ y ∈ u, y ∈ s) ∧ u.sup' hu id = x
        refine ⟨{x}, Finset.singleton_nonempty x, ?_, ?_⟩
        · intro y hy
          have hyx : y = x := by simpa using hy
          rw [hyx]
          exact hx
        · simp [Finset.sup'_singleton]
      exact himage.1 (Set.mem_image_of_mem f hxt)
    · intro b hb
      apply himage.2
      intro q hq
      rcases (Set.mem_image f t q).1 hq with ⟨x, hx, rfl⟩
      change ∃ u : Finset α, ∃ hu : u.Nonempty,
        (∀ z ∈ u, z ∈ s) ∧ u.sup' hu id = x at hx
      rcases hx with ⟨u, hu, hus, rfl⟩
      have hfiniteImage := hfinite (u : Set α) (u.sup' hu id) u.finite_toSet
        (Finset.isLUB_sup' hu)
      have hbU : ∀ z ∈ f '' (u : Set α), z ≤ b := by
        intro z hz
        rcases (Set.mem_image f (u : Set α) z).1 hz with ⟨y, hy, rfl⟩
        apply hb
        exact Set.mem_image_of_mem f (hus y hy)
      exact hfiniteImage.2 hbU
