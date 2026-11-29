module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Permutation is Product of Transpositions\"", "url": "https://proofwiki.org/wiki/Permutation_is_Product_of_Transpositions"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-u4mnbw0r.lean"], "exit": 0}, "proof_sha256": "5fc5ccd041ccc8c993beab9b9e5a1067c9e8c553c9131811ed3ede4a7a5161cb", "stored_at": "2026-11-24T14:00:25+00:00"}
-/

public section

/--
Let $S_n$ denote the [[Definition:Symmetric Group on n Letters|symmetric group on $n$ letters]].
Every [[Definition:Element|element]] of $S_n$ can be expressed as a product of [[Definition:Transposition|transpositions]].

Citation: {"source": "ProofWiki, \"Permutation is Product of Transpositions\"", "url": "https://proofwiki.org/wiki/Permutation_is_Product_of_Transpositions", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18220_dff2a63973 : ∀ n : ℕ, ∀ σ : Equiv.Perm (Fin n), ∃ l : List (Equiv.Perm (Fin n)), (∀ τ ∈ l, ∃ i j : Fin n, i ≠ j ∧ τ = Equiv.swap i j) ∧ l.prod = σ := by
  intro n σ
  obtain ⟨l, hl⟩ := Equiv.Perm.swapFactors σ
  exact ⟨l, hl.2, hl.1⟩
