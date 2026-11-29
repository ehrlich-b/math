module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Subgroup of Cyclic Group is Cyclic\"", "url": "https://proofwiki.org/wiki/Subgroup_of_Cyclic_Group_is_Cyclic"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ml25g_in.lean"], "exit": 0}, "proof_sha256": "adc2e2e61751bf47cdda597b554d3e2d48c5236966d2afe34f106598345c9ea1", "stored_at": "2026-11-24T13:00:35+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Cyclic Group|cyclic group]].
Let $H$ be a [[Definition:Subgroup|subgroup]] of $G$.
Then $H$ is [[Definition:Cyclic Group|cyclic]].

Citation: {"source": "ProofWiki, \"Subgroup of Cyclic Group is Cyclic\"", "url": "https://proofwiki.org/wiki/Subgroup_of_Cyclic_Group_is_Cyclic", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_71_2da38fefac : ∀ (G : Type*) [Group G] [IsCyclic G] (H : Subgroup G), IsCyclic H := by
  intros
  infer_instance
