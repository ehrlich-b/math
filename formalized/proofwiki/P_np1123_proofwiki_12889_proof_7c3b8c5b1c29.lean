module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Superset of Order Generating is Order Generating\"", "url": "https://proofwiki.org/wiki/Superset_of_Order_Generating_is_Order_Generating"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-oxzwq9yz.lean"], "exit": 0}, "proof_sha256": "7c3b8c5b1c29f5a38c47aebc573fd6a7a2e9d58dce0621886ba528cf956014e0", "stored_at": "2026-11-24T16:01:10+00:00"}
-/

public section

/--
Let $L = \left({S, \vee, \wedge, \preceq}\right)$ be a [[Definition:Complete Lattice|complete lattice]].
Let $X, Y$ be [[Definition:Subset|subsets]] of $S$ such that
:$X$ is [[Definition:Order Generating|order generating]]
and
:$X \subseteq Y$
Then $Y$ is [[Definition:Order Generating|order generating]].

Citation: {"source": "ProofWiki, \"Superset of Order Generating is Order Generating\"", "url": "https://proofwiki.org/wiki/Superset_of_Order_Generating_is_Order_Generating", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12889_4d173997c4 : ∀ {S : Type*} [CompleteLattice S] (X Y : Set S),
  (∀ a : S, ∃ T : Set S, T ⊆ X ∧ sSup T = a) →
  X ⊆ Y →
  ∀ a : S, ∃ T : Set S, T ⊆ Y ∧ sSup T = a := by
  intro S _ X Y hX hXY a; obtain ⟨T, hT, hsup⟩ := hX a; exact ⟨T, hT.trans hXY, hsup⟩
