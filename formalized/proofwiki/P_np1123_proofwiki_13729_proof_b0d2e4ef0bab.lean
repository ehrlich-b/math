module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Discrete Subgroup of Hausdorff Group is Closed\"", "url": "https://proofwiki.org/wiki/Discrete_Subgroup_of_Hausdorff_Group_is_Closed"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3pyo3g86.lean"], "exit": 0}, "proof_sha256": "b0d2e4ef0bab1914011997fca4fc45ad278494835f091f5262513dd45436a8ec", "stored_at": "2026-11-24T15:00:58+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Hausdorff Space|Hausdorff]] [[Definition:Topological Group|topological group]].
Let $H$ be a [[Definition:Discrete Subgroup|discrete subgroup]] of $G$.
Then $H$ is [[Definition:Closed Set (Topology)|closed]] in $G$.

Citation: {"source": "ProofWiki, \"Discrete Subgroup of Hausdorff Group is Closed\"", "url": "https://proofwiki.org/wiki/Discrete_Subgroup_of_Hausdorff_Group_is_Closed", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13729_ff381ce606 : ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (H : Subgroup G) [DiscreteTopology H], IsClosed (H : Set G) := by
  intros
  infer_instance
