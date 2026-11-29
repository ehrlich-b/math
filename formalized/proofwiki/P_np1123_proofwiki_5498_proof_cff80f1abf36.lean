module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Restriction of Mapping to Small Class is Small\"", "url": "https://proofwiki.org/wiki/Restriction_of_Mapping_to_Small_Class_is_Small"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-e8sxv331.lean"], "exit": 0}, "proof_sha256": "cff80f1abf3617dc34c5ad7933ccaea316d286f0450b2b5178675692c1303b8d", "stored_at": "2026-11-24T15:01:09+00:00"}
-/

public section

/--
Let $F$ be a [[Definition:Mapping|mapping]].
Let $A$ be a [[Definition:Small Class|small class]].
Then the [[Definition:Restriction of Mapping|restriction]] $F {\restriction_A}$ is a [[Definition:Small Class|small class]].

Citation: {"source": "ProofWiki, \"Restriction of Mapping to Small Class is Small\"", "url": "https://proofwiki.org/wiki/Restriction_of_Mapping_to_Small_Class_is_Small", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5498_d73eb58e3a : ∀ {α β : Type} (F : α → β) (A : Set α), ∃ G : Set (α × β), ∀ p : α × β, p ∈ G ↔ p.1 ∈ A ∧ p.2 = F p.1 := by
  intro α β F A
  exact ⟨{p | p.1 ∈ A ∧ p.2 = F p.1}, fun _ => Iff.rfl⟩
