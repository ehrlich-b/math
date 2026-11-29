module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cyclic Group is Simple iff Prime\"", "url": "https://proofwiki.org/wiki/Cyclic_Group_is_Simple_iff_Prime"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-vz2ooo1c.lean"], "exit": 0}, "proof_sha256": "9e45909b9dc1d20aa5ff80c6c7d14eb2c3b00f4ca7796a74600b90e91aa4f58e", "stored_at": "2026-11-24T15:01:07+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Cyclic Group|cyclic group]].
Then $G$ is [[Definition:Simple Group|simple]] {{iff}} $G$ is a [[Definition:Prime Group|prime group]].

Citation: {"source": "ProofWiki, \"Cyclic Group is Simple iff Prime\"", "url": "https://proofwiki.org/wiki/Cyclic_Group_is_Simple_iff_Prime", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4118_0e017ae6ec : ∀ {G : Type*} [Group G], IsCyclic G → (IsSimpleGroup G ↔ Nat.Prime (Nat.card G)) := by
  intro G _ h
  exact @Group.is_simple_iff_prime_card G ‹Group G›
    (@IsCyclic.isMulCommutative G ‹Group G› h)
