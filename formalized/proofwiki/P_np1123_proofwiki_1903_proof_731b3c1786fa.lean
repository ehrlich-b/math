module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Intersection of Reflexive Relations is Reflexive\"", "url": "https://proofwiki.org/wiki/Intersection_of_Reflexive_Relations_is_Reflexive"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ji3knm13.lean"], "exit": 0}, "proof_sha256": "731b3c1786fa6a5967742e1090a333a6f10981a4a6de7192638858ab94616adb", "stored_at": "2026-11-24T14:00:37+00:00"}
-/

public section

/--
The [[Definition:Set Intersection|intersection]] of two [[Definition:Reflexive Relation|reflexive relations]] is also a [[Definition:Reflexive Relation|reflexive relation]].

Citation: {"source": "ProofWiki, \"Intersection of Reflexive Relations is Reflexive\"", "url": "https://proofwiki.org/wiki/Intersection_of_Reflexive_Relations_is_Reflexive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1903_e2f17c7d5e : ∀ {α : Sort u} (r s : α → α → Prop), (∀ x, r x x) → (∀ x, s x x) → ∀ x, r x x ∧ s x x := by
  intros α r s hr hs x
  exact ⟨hr x, hs x⟩
