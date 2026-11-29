module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Proper and Prime iff Ultrafilter in Boolean Lattice\"", "url": "https://proofwiki.org/wiki/Proper_and_Prime_iff_Ultrafilter_in_Boolean_Lattice"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-r1zxtnkj.lean"], "exit": 0}, "proof_sha256": "8b381703eaa9dd2563207655abbce1950a7f10a020a0cceb42545415880f07dc", "stored_at": "2026-11-24T15:00:58+00:00"}
-/

public section

/--
Let $B = \left({S, \vee, \wedge, \neg, \preceq}\right)$ be a [[Definition:Boolean Lattice|Boolean lattice]].
Let $F$ be a [[Definition:Filter|filter]] in $B$.
Then
:$F$ is a [[Definition:Proper Subset|proper subset]] of $S$ and $F$ is a [[Definition:Prime Filter (Order Theory)|prime filter]] in $B$
{{iff}}:
:$F$ is [[Definition:Ultrafilter (Order Theory)|ultrafilter]] on $B$

Citation: {"source": "ProofWiki, \"Proper and Prime iff Ultrafilter in Boolean Lattice\"", "url": "https://proofwiki.org/wiki/Proper_and_Prime_iff_Ultrafilter_in_Boolean_Lattice", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13013_fd4f4b69bc : ∀ {α : Type*} [BooleanAlgebra α] (F : Set α), (⊤ ∈ F ∧ (∀ ⦃a b : α⦄, a ∈ F → b ∈ F → a ⊓ b ∈ F) ∧ (∀ ⦃a b : α⦄, a ∈ F → a ≤ b → b ∈ F)) → ((F ≠ Set.univ ∧ ∀ a b : α, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F) ↔ (F ≠ Set.univ ∧ ∀ a : α, a ∈ F ∨ aᶜ ∈ F)) := by
  intro α inst F hF
  constructor
  · rintro ⟨hproper, hprime⟩
    refine ⟨hproper, ?_⟩
    intro a
    exact hprime a aᶜ (by simpa using hF.1)
  · rintro ⟨hproper, hcompl⟩
    refine ⟨hproper, ?_⟩
    intro a b hab
    rcases hcompl a with ha | hac
    · exact Or.inl ha
    · have hmeet : (a ⊔ b) ⊓ aᶜ ∈ F := hF.2.1 hab hac
      have hle : (a ⊔ b) ⊓ aᶜ ≤ b := by
        calc
          (a ⊔ b) ⊓ aᶜ = b ⊓ aᶜ := by
            rw [inf_sup_right]
            simp
          _ ≤ b := inf_le_left
      exact Or.inr (hF.2.2 hmeet hle)
