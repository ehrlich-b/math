module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Mapping Composed with Bijection forming Bijection is Bijection\"", "url": "https://proofwiki.org/wiki/Mapping_Composed_with_Bijection_forming_Bijection_is_Bijection"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-c_r9o_bd.lean"], "exit": 0}, "proof_sha256": "d8476e05881f250c0b627f81161e6d95414f2fa268943fa07256efd954279cd1", "stored_at": "2026-11-24T12:00:34+00:00"}
-/

public section

/--
Let $A$, $B$ and $C$ be [[Definition:Set|sets]].
Let $f: A \to B$ and $g: B \to C$ be [[Definition:Mapping|mappings]].
Let the [[Definition:Composition of Mappings|composite mapping]] $g \circ f$ be a [[Definition:Bijection|bijection]].
Let either $f$ or $g$ be a [[Definition:Bijection|bijection]].
Then both $f$ and $g$ are [[Definition:Bijection|bijections]].

Citation: {"source": "ProofWiki, \"Mapping Composed with Bijection forming Bijection is Bijection\"", "url": "https://proofwiki.org/wiki/Mapping_Composed_with_Bijection_forming_Bijection_is_Bijection", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17999_72f4eaf4af : ∀ {A : Type*} {B : Type*} {C : Type*} (f : A → B) (g : B → C),
    Function.Bijective (g ∘ f) →
    (Function.Bijective f ∨ Function.Bijective g) →
    Function.Bijective f ∧ Function.Bijective g := by
  intro A B C f g hcomp hcase
  rcases hcomp with ⟨hcomp_inj, hcomp_surj⟩
  rcases hcase with hf | hg
  · refine ⟨hf, ?_⟩
    constructor
    · intro b₁ b₂ hgb
      obtain ⟨a₁, ha₁⟩ := hf.2 b₁
      obtain ⟨a₂, ha₂⟩ := hf.2 b₂
      have haa : a₁ = a₂ := by
        apply hcomp_inj
        simpa [Function.comp_apply, ha₁, ha₂] using hgb
      calc
        b₁ = f a₁ := ha₁.symm
        _ = f a₂ := congrArg f haa
        _ = b₂ := ha₂
    · intro c
      obtain ⟨a, ha⟩ := hcomp_surj c
      exact ⟨f a, by simpa [Function.comp_apply] using ha⟩
  · refine ⟨?_, hg⟩
    constructor
    · intro a₁ a₂ hfa
      apply hcomp_inj
      simp [Function.comp_apply, hfa]
    · intro b
      obtain ⟨a, ha⟩ := hcomp_surj (g b)
      refine ⟨a, ?_⟩
      apply hg.1
      simpa [Function.comp_apply] using ha
