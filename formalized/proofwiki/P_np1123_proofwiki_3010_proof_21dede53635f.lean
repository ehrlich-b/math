module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Interior Equals Closure of Subset of Discrete Space\"", "url": "https://proofwiki.org/wiki/Interior_Equals_Closure_of_Subset_of_Discrete_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-qgvd2rp2.lean"], "exit": 0}, "proof_sha256": "21dede53635fd179196c59beb27ab72bf6367d4668bf59e0bbabf08a1269ec64", "stored_at": "2026-11-24T14:00:26+00:00"}
-/

public section

/--
Let $A \subseteq S$.
Then:
:$A = A^\circ = A^-$
where:
:$A^\circ$ is the [[Definition:Interior (Topology)|interior]] of $A$
:$A^-$ is the [[Definition:Closure (Topology)|closure]] of $A$.

Citation: {"source": "ProofWiki, \"Interior Equals Closure of Subset of Discrete Space\"", "url": "https://proofwiki.org/wiki/Interior_Equals_Closure_of_Subset_of_Discrete_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3010_d009d62023 : ∀ {S : Type*} [TopologicalSpace S] [DiscreteTopology S] (A : Set S), A = interior A ∧ interior A = closure A := by
  intro S _ _ A
  have hA : IsOpen A := isOpen_discrete A
  have hAc : IsClosed A := isClosed_discrete A
  exact ⟨hA.interior_eq.symm, by rw [hA.interior_eq, hAc.closure_eq]⟩
