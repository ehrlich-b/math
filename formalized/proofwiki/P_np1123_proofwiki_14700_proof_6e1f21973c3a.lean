module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Locally Compact Space is Weakly Locally Compact\"", "url": "https://proofwiki.org/wiki/Locally_Compact_Space_is_Weakly_Locally_Compact"}
Model: gpt-6-luna
Run ID: chunk-1124-062703-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-lnzar0ns.lean"], "exit": 0}, "proof_sha256": "6e1f21973c3a2eac705699bd85a2fd3da14154f8b0d676c7765fc01a78ce8592", "stored_at": "2026-11-24T12:00:46+00:00"}
-/

public section

/--
Let $T = \struct{S, \tau}$ be a [[Definition:Locally Compact Space|locally compact topological space]].
Then $T$ is [[Definition:Weakly Locally Compact Space|weakly locally compact]].

Citation: {"source": "ProofWiki, \"Locally Compact Space is Weakly Locally Compact\"", "url": "https://proofwiki.org/wiki/Locally_Compact_Space_is_Weakly_Locally_Compact", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14700_674440b0c1 : ∀ (S : Type*) [TopologicalSpace S] [LocallyCompactSpace S], WeaklyLocallyCompactSpace S := by
  intro
  infer_instance
