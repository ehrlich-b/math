module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Product of Integers of form 4n + 1\"", "url": "https://proofwiki.org/wiki/Product_of_Integers_of_form_4n_+_1"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-2fasb5dl.lean"], "exit": 0}, "proof_sha256": "ef70406dbab4960e39e34155bcf96c95742fddc9ba06bc898db1160ca4026df2", "stored_at": "2026-11-24T14:00:28+00:00"}
-/

public section

/--
Let $m, n \in \Z$ such that both $m$ and $n$ are of the form $4 k + 1$ where $k \in \Z$.
Then $m n$ is also of the form $4 k + 1$.

Citation: {"source": "ProofWiki, \"Product of Integers of form 4n + 1\"", "url": "https://proofwiki.org/wiki/Product_of_Integers_of_form_4n_+_1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8258_a9abe25f4c : ∀ m n : ℤ, (∃ k : ℤ, m = 4 * k + 1) → (∃ k : ℤ, n = 4 * k + 1) → ∃ k : ℤ, m * n = 4 * k + 1 := by
  rintro m n ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨4 * a * b + a + b, by ring⟩
