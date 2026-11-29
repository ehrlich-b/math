module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Renaming Mapping from Set of Mappings on Single Element\"", "url": "https://proofwiki.org/wiki/Renaming_Mapping_from_Set_of_Mappings_on_Single_Element"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ct_yjwau.lean"], "exit": 0}, "proof_sha256": "f60f636523ccc6e8ae41038e17dc7d0a5b2f7061e1adbf7f410a87bf99b25ec3", "stored_at": "2026-11-24T12:00:41+00:00"}
-/

public section

/--
Let $X$ and $Y$ be [[Definition:Set|sets]].
Let $E$ be the [[Definition:Set|set]] of all [[Definition:Mapping|mappings]] from $X$ to $Y$.
Let $b \in X$.
Let $\mathcal R \subseteq E \times E$ be the [[Definition:Relation|relation]] on $E$ defined as:
:$\mathcal R := \set {\tuple {f, g} \in \mathcal R: \map f b = \map g b}$
Let $e_b: E / \mathcal R \to Y$ be the [[Definition:Renaming Mapping|renaming mapping]] induced by $\mathcal R$.
Then $e_b$ is a [[Definition:Bijection|bijection]].

Citation: {"source": "ProofWiki, \"Renaming Mapping from Set of Mappings on Single Element\"", "url": "https://proofwiki.org/wiki/Renaming_Mapping_from_Set_of_Mappings_on_Single_Element", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10519_6d40728019 : ∀ (X Y : Type*) (b : X), let r : Setoid (X → Y) := { r := fun f g => f b = g b, iseqv := ⟨by intro f; rfl, by intro f g h; exact h.symm, by intro f g j h k; exact h.trans k⟩ }; Function.Bijective (Quotient.lift (s := r) (fun f : X → Y => f b) (by intro f g h; exact h)) := by
  intro X Y b
  dsimp
  constructor
  · intro q₁ q₂ h
    refine (Quotient.inductionOn₂ (motive := fun q₁ q₂ =>
      (Quotient.lift (fun f : X → Y => f b) (by intro f g h; exact h) q₁ =
        Quotient.lift (fun f : X → Y => f b) (by intro f g h; exact h) q₂) → q₁ = q₂) q₁ q₂ ?_) h
    intro f g hfg
    change f b = g b at hfg
    exact Quotient.sound hfg
  · intro y
    exact ⟨Quotient.mk _ (fun _ : X => y), rfl⟩
