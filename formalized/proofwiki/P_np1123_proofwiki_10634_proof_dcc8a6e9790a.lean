module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power of Real Number greater than One is Unbounded Above\"", "url": "https://proofwiki.org/wiki/Power_of_Real_Number_greater_than_One_is_Unbounded_Above"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-x7delxk2.lean"], "exit": 0}, "proof_sha256": "dcc8a6e9790a8aa4f25ea513d7f80717aadc0fd5889d6b894296adf427e972c1", "stored_at": "2026-11-24T16:01:00+00:00"}
-/

public section

/--
Let $x \in \R$ be a [[Definition:Real Number|real number]] such that $x > 1$.
Let [[Definition:Set|set]] $S = \set {x^n: n \in \N}$.
Then $S$ is [[Definition:Unbounded Above Set|unbounded above]].

Citation: {"source": "ProofWiki, \"Power of Real Number greater than One is Unbounded Above\"", "url": "https://proofwiki.org/wiki/Power_of_Real_Number_greater_than_One_is_Unbounded_Above", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10634_ebf78b92c1 : ∀ x : ℝ, x > 1 → ¬ BddAbove (Set.range fun n : ℕ => x ^ n) := by
  intro x hx hbound
  obtain ⟨b, hb⟩ := hbound
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b hx
  exact (not_le_of_gt hn) (hb ⟨n, rfl⟩)
