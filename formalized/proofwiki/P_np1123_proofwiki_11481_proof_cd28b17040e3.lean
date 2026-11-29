module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cardinality of Power Set is Invariant\"", "url": "https://proofwiki.org/wiki/Cardinality_of_Power_Set_is_Invariant"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-izz4bc7_.lean"], "exit": 0}, "proof_sha256": "cd28b17040e3c94c24b2c87f139050daf2d0f44b6ffe4c7474578f4ca6a212ae", "stored_at": "2026-11-24T15:00:57+00:00"}
-/

public section

/--
Let $X, Y$ be [[Definition:Set|sets]].
Let $\card X = \card Y$
where $\card X$ denotes the [[Definition:Cardinality|cardinality]] of $X$.
Then:
:$\card {\powerset X} = \card {\powerset Y}$
where $\powerset X$ denotes the [[Definition:Power Set|power set]] of $X$.

Citation: {"source": "ProofWiki, \"Cardinality of Power Set is Invariant\"", "url": "https://proofwiki.org/wiki/Cardinality_of_Power_Set_is_Invariant", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11481_bbb555910a : ∀ {α : Type*} (X Y : Set α), Cardinal.mk X = Cardinal.mk Y → Cardinal.mk (Set X) = Cardinal.mk (Set Y) := by
  intro α X Y h
  exact Cardinal.mk_congr (Equiv.setCongr (Classical.choice (Cardinal.eq.mp h)))
