module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Successor in Limit Ordinal\"", "url": "https://proofwiki.org/wiki/Successor_in_Limit_Ordinal"}
Model: gpt-6-luna
Run ID: chunk-1124-055918-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-n_v611eg.lean"], "exit": 0}, "proof_sha256": "578df4c568ac4451100d2a3b5bc2a17d4df52fcc27eedd3c84e3b26fa662d5cb", "stored_at": "2026-11-24T12:00:37+00:00"}
-/

public section

/--
Suppose that $x$ is a [[Definition:Limit Ordinal|limit ordinal]] and that $y \in x$.
Then $y^+ \in x$ where $y^+$ denotes the [[Definition:Successor Set|successor set]] of $y$:
:$\forall y \in x: y^+ \in x$

Citation: {"source": "ProofWiki, \"Successor in Limit Ordinal\"", "url": "https://proofwiki.org/wiki/Successor_in_Limit_Ordinal", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5355_d54bf4121c : ∀ x : Ordinal, Order.IsSuccLimit x → ∀ y : Ordinal, y < x → Order.succ y < x := fun _ hx _ hy => hx.succ_lt hy
