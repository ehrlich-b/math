module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Domain of Injection to Countable Set is Countable\"", "url": "https://proofwiki.org/wiki/Domain_of_Injection_to_Countable_Set_is_Countable"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-1fuwu77x.lean"], "exit": 0}, "proof_sha256": "bcdf9ec5f9610510371686e6c1f8b513cab5116e48cefb008679ee4fec5260a1", "stored_at": "2026-11-24T14:00:31+00:00"}
-/

public section

/--
Let $X$ be a [[Definition:Set|set]], and let $Y$ be a [[Definition:Countable Set|countable set]].
Let $f: X \to Y$ be an [[Definition:Injection|injection]].
Then $X$ is also [[Definition:Countable Set|countable]].

Citation: {"source": "ProofWiki, \"Domain of Injection to Countable Set is Countable\"", "url": "https://proofwiki.org/wiki/Domain_of_Injection_to_Countable_Set_is_Countable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1697_914dc011e7 : ∀ (α β : Type*) (X : Set α) (Y : Set β), Y.Countable → ∀ (f : X → Y), Function.Injective f → X.Countable := by
  intro α β X Y hY f hf
  obtain ⟨g, hg⟩ := hY.exists_injective_nat'
  exact ⟨⟨g ∘ f, hg.comp hf⟩⟩
