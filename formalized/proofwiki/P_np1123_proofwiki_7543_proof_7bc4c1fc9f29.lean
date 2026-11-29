module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Injection has Surjective Left Inverse Mapping\"", "url": "https://proofwiki.org/wiki/Injection_has_Surjective_Left_Inverse_Mapping"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4txlgd31.lean"], "exit": 0}, "proof_sha256": "7bc4c1fc9f2913986a4240b76414cc8c746077419c1b5e81cf363c8634b3e8b6", "stored_at": "2026-11-24T14:00:33+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]] such that $S \ne \O$.
Let $f: S \to T$ be a [[Definition:Injection|injection]].
Then there exists a [[Definition:Surjection|surjection]] $g: T \to S$ such that:
:$g \circ f = I_S$

Citation: {"source": "ProofWiki, \"Injection has Surjective Left Inverse Mapping\"", "url": "https://proofwiki.org/wiki/Injection_has_Surjective_Left_Inverse_Mapping", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7543_56a1dfe4c9 : ∀ {S T : Type*}, Nonempty S → (f : S → T) → Function.Injective f → ∃ g : T → S, Function.Surjective g ∧ g ∘ f = id := by
  classical
  intro S T hS f hf
  let g : T → S := fun t =>
    if h : ∃ s, f s = t then Classical.choose h else Classical.choice hS
  have hgf : ∀ s, g (f s) = s := by
    intro s
    dsimp [g]
    have h : ∃ x : S, f x = f s := ⟨s, rfl⟩
    rw [dite_eq_left h]
    apply hf
    exact Classical.choose_spec h
  refine ⟨g, (fun s => ⟨f s, hgf s⟩), ?_⟩
  funext s
  exact hgf s
