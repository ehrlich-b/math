module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Mapping is Injection and Surjection iff Inverse is Mapping\"", "url": "https://proofwiki.org/wiki/Mapping_is_Injection_and_Surjection_iff_Inverse_is_Mapping"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["Classical.choice"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9wgecr4y.lean"], "exit": 0}, "proof_sha256": "1186a011c0ac0aa5cf775a9d41631137aa2cba7771656ba961d7517158fab4c1", "stored_at": "2026-11-24T15:01:11+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]].
Let $f: S \to T$ be a [[Definition:Mapping|mapping]].
Then:
: $f: S \to T$ can be defined as a [[Definition:Bijection/Definition 1|bijection]] in the sense that:
::$(1): \quad f$ is an [[Definition:Injection|injection]]
::$(2): \quad f$ is a [[Definition:Surjection|surjection]]
{{iff}}:
:the [[Definition:Inverse of Mapping|inverse]] $f^{-1}$ of $f$ is itself a [[Definition:Mapping|mapping]].

Citation: {"source": "ProofWiki, \"Mapping is Injection and Surjection iff Inverse is Mapping\"", "url": "https://proofwiki.org/wiki/Mapping_is_Injection_and_Surjection_iff_Inverse_is_Mapping", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8195_d1c24a12a7 : ∀ (S T : Type*) (f : S → T), Function.Bijective f ↔ ∃ g : T → S, Function.LeftInverse g f ∧ Function.RightInverse g f := by
  intro S T f
  constructor
  · intro hf
    classical
    let g : T → S := fun y => Classical.choose (hf.2 y)
    refine ⟨g, ?_, ?_⟩
    · exact fun x => hf.1 (Classical.choose_spec (hf.2 (f x)))
    · exact fun y => Classical.choose_spec (hf.2 y)
  · rintro ⟨g, hleft, hright⟩
    constructor
    · intro x₁ x₂ h
      calc
        x₁ = g (f x₁) := (hleft x₁).symm
        _ = g (f x₂) := congrArg g h
        _ = x₂ := hleft x₂
    · intro y
      exact ⟨g y, hright y⟩
