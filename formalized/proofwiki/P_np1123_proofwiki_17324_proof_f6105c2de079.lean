module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Limit of Modulo Operation/Limit 1\"", "url": "https://proofwiki.org/wiki/Limit_of_Modulo_Operation/Limit_1"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-litz9d2u.lean"], "exit": 0}, "proof_sha256": "f6105c2de079db9b46a70210c838fcbf94f2655290e48df027d531cefe2801d9", "stored_at": "2026-11-24T15:01:19+00:00"}
-/

public section

/--
Let $x$ and $y$ be [[Definition:Real Number|real numbers]].
Let $x \bmod y$ denote the [[Definition:Modulo Operation|modulo operation]].
Then $\displaystyle \lim_{y \mathop \to 0} x \bmod y = 0$.

Citation: {"source": "ProofWiki, \"Limit of Modulo Operation/Limit 1\"", "url": "https://proofwiki.org/wiki/Limit_of_Modulo_Operation/Limit_1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17324_2d23097625 : ∀ x : ℝ, Filter.Tendsto (fun y : ℝ => x % y) (nhdsWithin (0 : ℝ) {y : ℝ | y ≠ 0}) (nhds (0 : ℝ)) := by
  intro x
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp [hy]
