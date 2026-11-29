module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Mapping Bounded on Union iff Bounded on Each Component/Real-Valued Function\"", "url": "https://proofwiki.org/wiki/Mapping_Bounded_on_Union_iff_Bounded_on_Each_Component/Real-Valued_Function"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-wn1fe1zn.lean"], "exit": 0}, "proof_sha256": "489a58f601a147d0596a7c35cc8148f1888956569adc9b727c02ac4a57ce0051", "stored_at": "2026-11-24T14:00:28+00:00"}
-/

public section

/--
Let $f$ be a [[Definition:Real-Valued Function|real-valued function]].
Then:
: $f$ is [[Definition:Bounded Real-Valued Function|bounded]] on the [[Definition:Set Union|union]] of a [[Definition:Finite|finite]] number of [[Definition:Set|sets]] within the [[Definition:domain|domain]] of $f$
{{iff}}:
:$f$ is [[Definition:Bounded Real-Valued Function|bounded]] on each of the sets.

Citation: {"source": "ProofWiki, \"Mapping Bounded on Union iff Bounded on Each Component/Real-Valued Function\"", "url": "https://proofwiki.org/wiki/Mapping_Bounded_on_Union_iff_Bounded_on_Each_Component/Real-Valued_Function", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8304_c23966f184 : ∀ {α : Type*} (f : α → ℝ) (S : Finset (Set α)),
  (∃ C : ℝ, ∀ x, (∃ s, s ∈ S ∧ x ∈ s) → |f x| ≤ C) ↔
    ∀ s ∈ S, ∃ C : ℝ, ∀ x ∈ s, |f x| ≤ C := by
  intro α f S
  constructor
  · rintro ⟨C, hC⟩ s hs
    exact ⟨C, fun x hx => hC x ⟨s, hs, hx⟩⟩
  · intro h
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, ?_⟩
      intro x hx
      rcases hx with ⟨s, hs, _⟩
      simp at hs
    | @insert a S ha ih =>
      obtain ⟨C₁, h₁⟩ := h a (by simp)
      have hS : ∀ s ∈ S, ∃ C : ℝ, ∀ x ∈ s, |f x| ≤ C :=
        fun s hs => h s (Finset.mem_insert_of_mem hs)
      obtain ⟨C₂, h₂⟩ := ih hS
      refine ⟨max C₁ C₂, ?_⟩
      intro x hx
      rcases hx with ⟨s, hs, hxs⟩
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact (h₁ x hxs).trans (le_max_left _ _)
      · exact (h₂ x ⟨s, hs, hxs⟩).trans (le_max_right _ _)
