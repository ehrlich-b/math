module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Russell's Paradox\"", "url": "https://proofwiki.org/wiki/Russell's_Paradox"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3d7r3ums.lean"], "exit": 0}, "proof_sha256": "d8c8d6536fffa2eb41e6450b19f00abfe0557971e2606e8692fd8e8930dac981", "stored_at": "2026-11-24T15:01:09+00:00"}
-/

public section

/--
The [[Axiom:Comprehension Principle|comprehension principle]] leads to a [[Definition:Contradiction|contradiction]].

Citation: {"source": "ProofWiki, \"Russell's Paradox\"", "url": "https://proofwiki.org/wiki/Russell's_Paradox", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_54_756f7c2246 : ∀ (α : Type) (mem : α → α → Prop), (∀ p : α → Prop, ∃ s : α, ∀ x : α, mem x s ↔ p x) → False := by
  intro α mem h
  obtain ⟨s, hs⟩ := h (fun x => ¬ mem x x)
  have hs' : mem s s ↔ ¬ mem s s := hs s
  have hn : ¬ mem s s := fun hss => (hs'.mp hss) hss
  exact hn (hs'.mpr hn)
