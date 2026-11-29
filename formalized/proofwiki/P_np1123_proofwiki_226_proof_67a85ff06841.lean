module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Surjection iff Right Cancellable\"", "url": "https://proofwiki.org/wiki/Surjection_iff_Right_Cancellable"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mhgvy3pt.lean"], "exit": 0}, "proof_sha256": "67a85ff06841aa402d66a711f5631e7acc056c8b25996e4377408e119f88f2dc", "stored_at": "2026-11-24T14:00:32+00:00"}
-/

public section

/--
Let $f$ be a [[Definition:Mapping|mapping]].
Then $f$ is a [[Definition:Surjection|surjection]] {{iff}} $f$ is [[Definition:Right Cancellable Mapping|right cancellable]].

Citation: {"source": "ProofWiki, \"Surjection iff Right Cancellable\"", "url": "https://proofwiki.org/wiki/Surjection_iff_Right_Cancellable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_226_3808c28f48 : ∀ {X Y : Type*} (f : X → Y), Function.Surjective f ↔ ∀ {Z : Type*} (g h : Y → Z), g ∘ f = h ∘ f → g = h := by
  classical
  intro X Y f
  constructor
  · intro hf Z g h hcomp
    funext y
    obtain ⟨x, rfl⟩ := hf y
    simpa only [Function.comp_apply] using congrFun hcomp x
  · intro hc y
    by_contra hy
    let g : Y → ULift Prop := fun z => ULift.up (z = y)
    let h : Y → ULift Prop := fun _ => ULift.up False
    have hcomp : g ∘ f = h ∘ f := by
      funext x
      apply congrArg ULift.up
      apply propext
      constructor
      · intro hxy
        exact hy ⟨x, hxy⟩
      · exact False.elim
    have heq := hc (Z := ULift Prop) g h hcomp
    have hyy := congrArg ULift.down (congrFun heq y)
    simp [g, h] at hyy
