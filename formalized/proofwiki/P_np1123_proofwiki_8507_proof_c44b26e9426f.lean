module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Relation is Reflexive Symmetric and Antisymmetric iff Diagonal Relation\"", "url": "https://proofwiki.org/wiki/Relation_is_Reflexive_Symmetric_and_Antisymmetric_iff_Diagonal_Relation"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o6j6ok4e.lean"], "exit": 0}, "proof_sha256": "c44b26e9426f82ff779a6ad4217818782d773f69152c70058b83cf395f9a8d8b", "stored_at": "2026-11-24T14:00:34+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\RR \subseteq S \times S$ be a [[Definition:Relation|relation]] in $S$.
Then:
:$\RR$ is [[Definition:Reflexive Relation|reflexive]], [[Definition:Symmetric Relation|symmetric]] and [[Definition:Antisymmetric Relation|antisymmetric]]
{{iff}}:
:$\RR$ is the [[Definition:Diagonal Relation|diagonal relation]] $\Delta_S$.

Citation: {"source": "ProofWiki, \"Relation is Reflexive Symmetric and Antisymmetric iff Diagonal Relation\"", "url": "https://proofwiki.org/wiki/Relation_is_Reflexive_Symmetric_and_Antisymmetric_iff_Diagonal_Relation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8507_b02815c8c8 : ∀ {α : Type*} (S : Set α) (R : Set (S × S)), ((∀ x : S, (x, x) ∈ R) ∧ (∀ x y : S, (x, y) ∈ R → (y, x) ∈ R) ∧ (∀ x y : S, (x, y) ∈ R → (y, x) ∈ R → x = y)) ↔ R = {p : S × S | p.1 = p.2} := by
  intro α S R
  constructor
  · rintro ⟨hrefl, hsymm, hasymm⟩
    ext p
    change p ∈ R ↔ p.1 = p.2
    constructor
    · intro hp
      exact hasymm p.1 p.2 hp (hsymm p.1 p.2 hp)
    · intro hp
      rcases p with ⟨x, y⟩
      change x = y at hp
      subst y
      exact hrefl x
  · intro hR
    rw [hR]
    constructor
    · intro x
      change x = x
      rfl
    · constructor
      · intro x y h
        change x = y at h
        rw [h]
        rfl
      · intro x y h _
        change x = y at h
        exact h
