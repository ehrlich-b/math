module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Special Orthogonal Group is Subgroup of Orthogonal Group\"", "url": "https://proofwiki.org/wiki/Special_Orthogonal_Group_is_Subgroup_of_Orthogonal_Group"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3nhj704f.lean"], "exit": 0}, "proof_sha256": "955c35eee2e7c921653e3a5591f616bb028313a600265ed24fa3ef929abde988", "stored_at": "2026-11-24T15:01:20+00:00"}
-/

public section

/--
Let $k$ be a [[Definition:Field (Abstract Algebra)|field]].
Let $\map {\operatorname O} {n, k}$ be the $n$th [[Definition:Orthogonal Group|orthogonal group]] on $k$.
Let $\map {\operatorname {SO} } {n, k}$ be the $n$th [[Definition:Special Orthogonal Group|special orthogonal group]] on $k$.
Then $\map {\operatorname {SO} } {n, k}$ is a [[Definition:Subgroup|subgroup]] of $\map {\operatorname O} {n, k}$.

Citation: {"source": "ProofWiki, \"Special Orthogonal Group is Subgroup of Orthogonal Group\"", "url": "https://proofwiki.org/wiki/Special_Orthogonal_Group_is_Subgroup_of_Orthogonal_Group", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12834_766174c067 : ∀ (k : Type*) [Field k] (n : ℕ),
    Matrix.specialOrthogonalGroup (Fin n) k ≤ Matrix.orthogonalGroup (Fin n) k := by intro k _ n A h; exact h.1
