module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Relation between Two Ordinals\"", "url": "https://proofwiki.org/wiki/Relation_between_Two_Ordinals"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4oa9mdgt.lean"], "exit": 0}, "proof_sha256": "d0ddeeb8d53feba7e80e77d66d9cd88fea2bf543991830ef2a1a63e1be98aba5", "stored_at": "2026-11-24T14:00:31+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Ordinal|ordinals]].
Then either $S \subseteq T$ [[Definition:Disjunction|or]] $T \subseteq S$.

Citation: {"source": "ProofWiki, \"Relation between Two Ordinals\"", "url": "https://proofwiki.org/wiki/Relation_between_Two_Ordinals", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1768_95f939d001 : ∀ S T : Ordinal, S ≤ T ∨ T ≤ S := by
  exact fun S T => le_total S T
