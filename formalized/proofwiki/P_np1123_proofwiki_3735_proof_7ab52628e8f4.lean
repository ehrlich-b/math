module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Real Ordering Incompatible with Subtraction\"", "url": "https://proofwiki.org/wiki/Real_Ordering_Incompatible_with_Subtraction"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3b1tcsf2.lean"], "exit": 0}, "proof_sha256": "7ab52628e8f4bb46ac61e5228a88677777052829942d1f6bbc69b2503af7034b", "stored_at": "2026-11-24T15:01:06+00:00"}
-/

public section

/--
Let $a, b, c, d \in R$ be [[Definition:Real Number|real numbers]] such that $a > b$ and $c > d$.
Then it does not necessarily hold that:
:$a - c > b - d$

Citation: {"source": "ProofWiki, \"Real Ordering Incompatible with Subtraction\"", "url": "https://proofwiki.org/wiki/Real_Ordering_Incompatible_with_Subtraction", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3735_22f429762a : ∃ a b c d : ℝ, a > b ∧ c > d ∧ ¬ (a - c > b - d) := by
  refine ⟨1, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
