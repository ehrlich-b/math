module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Topological Closure of Subset is Subset of Topological Closure\"", "url": "https://proofwiki.org/wiki/Topological_Closure_of_Subset_is_Subset_of_Topological_Closure"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-d4_rtlu5.lean"], "exit": 0}, "proof_sha256": "3ea4bbf5d636f47a31fd7243251b13f86da518e5abe13043f92569cc3ccec756", "stored_at": "2026-11-24T13:00:38+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Topological Space|topological space]].
Let $H \subseteq K$ and $K \subseteq S$.
Then:
:$\map \cl H \subseteq \map \cl K$
where $\map \cl H$ denotes the [[Definition:Closure (Topology)|closure]] of $H$.

Citation: {"source": "ProofWiki, \"Topological Closure of Subset is Subset of Topological Closure\"", "url": "https://proofwiki.org/wiki/Topological_Closure_of_Subset_is_Subset_of_Topological_Closure", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1430_3635102d07 : ∀ {S : Type*} [TopologicalSpace S] (H K : Set S), H ⊆ K → closure H ⊆ closure K := by
  intro _ _ _ _ h
  exact closure_mono h
