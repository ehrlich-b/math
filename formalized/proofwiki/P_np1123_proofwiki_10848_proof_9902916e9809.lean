module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Surjection iff Right Cancellable/Necessary Condition\"", "url": "https://proofwiki.org/wiki/Surjection_iff_Right_Cancellable/Necessary_Condition"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-dzoejcpt.lean"], "exit": 0}, "proof_sha256": "9902916e98092cb3c9446e4bb2d7bb1a71c4d73d785e685d7041036ac74ecf4f", "stored_at": "2026-11-24T12:00:39+00:00"}
-/

public section

/--
Let $f$ be a [[Definition:Surjection|surjection]].
Then $f$ is [[Definition:Right Cancellable Mapping|right cancellable]].

Citation: {"source": "ProofWiki, \"Surjection iff Right Cancellable/Necessary Condition\"", "url": "https://proofwiki.org/wiki/Surjection_iff_Right_Cancellable/Necessary_Condition", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10848_05468b23ca : ∀ {α β γ : Type*} (f : α → β), Function.Surjective f → ∀ (g h : β → γ), (g ∘ f) = (h ∘ f) → g = h := by
  intro α β γ f hf g h hcomp
  funext y
  obtain ⟨x, rfl⟩ := hf y
  simpa using congrFun hcomp x
