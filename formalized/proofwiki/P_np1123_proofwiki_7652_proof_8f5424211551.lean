module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Axiom:Axiom of Choice for Finite Sets/Proof from Hall's Marriage Theorem\"", "url": "https://proofwiki.org/wiki/Axiom:Axiom_of_Choice_for_Finite_Sets/Proof_from_Hall's_Marriage_Theorem"}
Model: gpt-6-luna
Run ID: chunk-1124-084435-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ziel_9hf.lean"], "exit": 0}, "proof_sha256": "8f5424211551b9b8cfa3b192caa41dc4ff22c4ad55bb64bb3fab18e48c84ce30", "stored_at": "2026-11-24T15:00:51+00:00"}
-/

public section

/--
Suppose that [[Hall's Marriage Theorem/General Set|Hall's Marriage Theorem]] holds for all [[Definition:Set|sets]] of [[Definition:Finite Set|finite sets]].
Let $\SS$ be a [[Definition:Non-Empty Set|non-empty]] [[Definition:Set of Sets|set]] of [[Definition:Finite Set|finite]], [[Definition:Non-Empty Set|non-empty sets]].
Then there exists a [[Definition:Choice Function|choice function]] for $\SS$.

Citation: {"source": "ProofWiki, \"Axiom:Axiom of Choice for Finite Sets/Proof from Hall's Marriage Theorem\"", "url": "https://proofwiki.org/wiki/Axiom:Axiom_of_Choice_for_Finite_Sets/Proof_from_Hall's_Marriage_Theorem", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7652_12ff47ae8b : (∀ (α : Type) (F : Set (Set α)), (∀ A ∈ F, A.Finite) → (∀ T : Set (Set α), T ⊆ F → T.Finite → (⋃₀ T).Finite → T.ncard ≤ (⋃₀ T).ncard) → ∃ f : F → α, Function.Injective f ∧ ∀ A : F, f A ∈ (A : Set α)) → ∀ (α : Type) (S : Set (Set α)), S.Nonempty → (∀ A ∈ S, A.Finite ∧ A.Nonempty) → ∃ f : S → α, ∀ A : S, f A ∈ (A : Set α) := by
  intro hall α S hS hprops
  classical
  let B : S → Set (α × S) := fun A => (fun a : α => (a, A)) '' (A : Set α)
  let F : Set (Set (α × S)) := Set.range B
  have hFfinite : ∀ C ∈ F, C.Finite := by
    rintro C ⟨A, rfl⟩
    exact (hprops A A.property).1.image _
  have hFnonempty : ∀ C ∈ F, C.Nonempty := by
    rintro C ⟨A, rfl⟩
    obtain ⟨a, ha⟩ := (hprops A A.property).2
    exact ⟨(a, A), Set.mem_image_of_mem _ ha⟩
  have htag : ∀ C ∈ F, ∀ p, p ∈ C → C = B p.2 := by
    rintro C ⟨A, rfl⟩ p hp
    rcases hp with ⟨a, ha, hpair⟩
    cases hpair
    rfl
  have hβ : Nonempty (α × S) := by
    obtain ⟨A, hA⟩ := hS
    obtain ⟨a, _⟩ := (hprops A hA).2
    exact ⟨(a, ⟨A, hA⟩)⟩
  have hHall : ∀ T : Set (Set (α × S)), T ⊆ F → T.Finite → (⋃₀ T).Finite →
      T.ncard ≤ (⋃₀ T).ncard := by
    intro T hTF hT hU
    let sel : Set (α × S) → α × S := fun C =>
      if hC : C ∈ T then Classical.choose (hFnonempty C (hTF hC))
      else Classical.choice hβ
    have hsel : ∀ C ∈ T, sel C ∈ C := by
      intro C hC
      simpa [sel, hC] using Classical.choose_spec (hFnonempty C (hTF hC))
    have hinj : Set.InjOn sel T := by
      intro C hC D hD hEq
      have htagC := htag C (hTF hC) (sel C) (hsel C hC)
      have htagD := htag D (hTF hD) (sel D) (hsel D hD)
      calc
        C = B (sel C).2 := htagC
        _ = B (sel D).2 := congrArg B (congrArg Prod.snd hEq)
        _ = D := htagD.symm
    have hmaps : Set.MapsTo sel T (⋃₀ T) := by
      intro C hC
      exact Set.mem_sUnion.mpr ⟨C, hC, hsel C hC⟩
    have henc : T.encard ≤ (⋃₀ T).encard :=
      Set.encard_le_encard_of_injOn hmaps hinj
    rw [← Nat.cast_le (α := ℕ∞), hT.cast_ncard_eq, hU.cast_ncard_eq]
    exact henc
  obtain ⟨g, hg⟩ := hall (α × S) F hFfinite hHall
  refine ⟨fun A => (g ⟨B A, ⟨A, rfl⟩⟩).1, ?_⟩
  intro A
  have hm := hg.2 ⟨B A, ⟨A, rfl⟩⟩
  change (g ⟨B A, ⟨A, rfl⟩⟩) ∈ (fun a : α => (a, A)) '' (A : Set α) at hm
  rcases hm with ⟨a, ha, hpair⟩
  have hfst : (g ⟨B A, ⟨A, rfl⟩⟩).1 = a := congrArg Prod.fst hpair.symm
  change (g ⟨B A, ⟨A, rfl⟩⟩).1 ∈ (A : Set α)
  exact hfst ▸ ha
