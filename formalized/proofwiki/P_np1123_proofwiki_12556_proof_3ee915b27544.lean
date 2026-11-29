module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Relation Segment is Increasing\"", "url": "https://proofwiki.org/wiki/Relation_Segment_is_Increasing"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-xd60cdon.lean"], "exit": 0}, "proof_sha256": "3ee915b2754469f4ce38d87c225814f534ceabac2da1c6841978655b8c1dd6f1", "stored_at": "2026-11-24T13:00:31+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\RR, \QQ$ be [[Definition:Relation|relations]] on $S$ such that
:$\RR \subseteq \QQ$
Let $x \in S$.
Then
:$x^\RR \subseteq x^\QQ$
where $x^\RR$ denotes the [[Definition:Relation Segment|$\RR$-segment]] of $x$.

Citation: {"source": "ProofWiki, \"Relation Segment is Increasing\"", "url": "https://proofwiki.org/wiki/Relation_Segment_is_Increasing", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12556_289b131401 : ∀ {α : Type*} (S : Set α) (RR QQ : Set (S × S)), RR ⊆ QQ → ∀ (x : S), {y : S | (y, x) ∈ RR} ⊆ {y : S | (y, x) ∈ QQ} := by
  intro α S RR QQ h x y hy
  exact h hy
