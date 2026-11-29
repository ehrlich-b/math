module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set is Equivalent to Image under Injection\"", "url": "https://proofwiki.org/wiki/Set_is_Equivalent_to_Image_under_Injection"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["Classical.choice"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4tmgpsg3.lean"], "exit": 0}, "proof_sha256": "2a04365d20496bf85f5865c2bfb70428c3250e910342291394878be47e7cb709", "stored_at": "2026-11-24T12:00:44+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]].
Let $f: S \to T$ be an [[Definition:Injection|injection]].
Then the [[Definition:Image of Subset under Mapping|image]] of $S$ under $f$ is [[Definition:Set Equivalence|equivalent]] to $S$.

Citation: {"source": "ProofWiki, \"Set is Equivalent to Image under Injection\"", "url": "https://proofwiki.org/wiki/Set_is_Equivalent_to_Image_under_Injection", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5659_6e7d50e5cc : ∀ {α β : Type*} (S : Set α) (T : Set β) (f : S → T), Function.Injective f → Nonempty (S ≃ Set.range f) := by
  intro α β S T f hf
  exact ⟨Equiv.ofBijective (fun x : S => ⟨f x, ⟨x, rfl⟩⟩)
    ⟨(fun x y h => hf (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, Subtype.ext hx⟩⟩⟩
