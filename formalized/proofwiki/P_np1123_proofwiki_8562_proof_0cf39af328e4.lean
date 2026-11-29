module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closure of Union of Singleton Rationals is Real Number Line\"", "url": "https://proofwiki.org/wiki/Closure_of_Union_of_Singleton_Rationals_is_Real_Number_Line"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-c5e78tgd.lean"], "exit": 0}, "proof_sha256": "0cf39af328e40393df4ea17f7a4d500c4ecca1bb4df9bbe1080d9f1e5b62609b", "stored_at": "2026-11-24T16:00:57+00:00"}
-/

public section

/--
Let $\struct {\Q, \tau_d}$ be the [[Definition:Rational Number Space|rational number space]] under the [[Definition:Euclidean Topology on Real Number Line|usual (Euclidean) topology]] $\tau_d$.
Let $B_\alpha$ be the [[Definition:Singleton|singleton]] containing the [[Definition:Rational Number|rational number]] $\alpha$.
Then the [[Definition:Closure (Topology)|closure]] in the [[Definition:Set|set]] of [[Definition:Real Number|real numbers]] $\R$ of the [[Definition:Set Union|union]] of all $B_\alpha$ is $\R$ itself:
:$\displaystyle \map \cl {\bigcup_{\alpha \mathop \in \Q} B_\alpha} = \R$

Citation: {"source": "ProofWiki, \"Closure of Union of Singleton Rationals is Real Number Line\"", "url": "https://proofwiki.org/wiki/Closure_of_Union_of_Singleton_Rationals_is_Real_Number_Line", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8562_44d34926c5 : closure (Set.range (fun q : ℚ => (q : ℝ))) = Set.univ := by
  exact Rat.denseRange_cast.closure_eq
