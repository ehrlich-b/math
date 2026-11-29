module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Double Pointed Fortissimo Space is Lindelöf\"", "url": "https://proofwiki.org/wiki/Double_Pointed_Fortissimo_Space_is_Lindelöf"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-fxxabxif.lean"], "exit": 0}, "proof_sha256": "333327764645cf4eee09d11474700a9a5554c8e67a0182eefbaf629660013e31", "stored_at": "2026-11-24T16:01:12+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Fortissimo Space|Fortissimo space]].
Let $T \times D$ be the [[Definition:Double Pointed Topology|double pointed topology]] on $T$.
Then $T \times D$ is a [[Definition:Lindelöf Space|Lindelöf space]].

Citation: {"source": "ProofWiki, \"Double Pointed Fortissimo Space is Lindelöf\"", "url": "https://proofwiki.org/wiki/Double_Pointed_Fortissimo_Space_is_Lindelöf", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3890_25ee6fa642 : ∀ (S : Type*) [Uncountable S] (τ : TopologicalSpace S) (p : S), (∀ U : Set S, τ.IsOpen U ↔ p ∉ U ∨ Uᶜ.Countable) → letI : TopologicalSpace S := τ; letI : TopologicalSpace (Fin 2) := ⊤; LindelofSpace (S × Fin 2) := by
  intro S hS τ p hp
  classical
  have hSlin : IsLindelof (Set.univ : Set S) := by
    apply isLindelof_iff_countable_subcover.mpr
    intro ι U hU hcov
    obtain ⟨i, hip⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ p))
    have hcompl : (U i)ᶜ.Countable := by
      rcases (hp (U i)).mp (hU i) with hn | hc
      · exact (hn hip).elim
      · exact hc
    let f : S → ι := fun x => Classical.choose (Set.mem_iUnion.mp (hcov (Set.mem_univ x)))
    have hf : ∀ x, x ∈ U (f x) := fun x => Classical.choose_spec
      (Set.mem_iUnion.mp (hcov (Set.mem_univ x)))
    let t : Set ι := insert i (f '' (U i)ᶜ)
    refine ⟨t, ?_, ?_⟩
    · exact (hcompl.image f).insert i
    · intro x hx
      by_cases hxi : x ∈ U i
      · exact Set.mem_iUnion₂.mpr ⟨i, by simp [t], hxi⟩
      · have hxcomp : x ∈ (U i)ᶜ := hxi
        exact Set.mem_iUnion₂.mpr ⟨f x, by
          simp [t, Set.mem_image_of_mem f hxcomp], hf x⟩
  let result : {u : Unit // @LindelofSpace (S × Fin 2)
      (@instTopologicalSpaceProd S (Fin 2) τ (⊤ : TopologicalSpace (Fin 2))) } := by
    letI : TopologicalSpace (Fin 2) := ⊤
    refine ⟨(), ?_⟩
    apply isLindelof_univ_iff.mp
    rw [show (Set.univ : Set (S × Fin 2)) =
        ⋃ i : Fin 2, Set.range (fun x : S => (x, i)) by
      ext z
      simp]
    refine isLindelof_iUnion fun i => ?_
    rw [← Set.image_univ]
    exact hSlin.image (continuous_id.prodMk continuous_const)
  exact result.property
