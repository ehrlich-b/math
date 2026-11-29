module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Surjection from Finite Set to Itself is Permutation\"", "url": "https://proofwiki.org/wiki/Surjection_from_Finite_Set_to_Itself_is_Permutation"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-i8qwzf8n.lean"], "exit": 0}, "proof_sha256": "4817c48f8912cc2a146412f559b5f40e1d307e41f70b71a9d72196d24000e17c", "stored_at": "2026-11-24T13:00:29+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Finite Set|finite set]].
Let $f: S \to S$ be an [[Definition:Surjection|surjection]].
Then $f$ is a [[Definition:Permutation|permutation]].

Citation: {"source": "ProofWiki, \"Surjection from Finite Set to Itself is Permutation\"", "url": "https://proofwiki.org/wiki/Surjection_from_Finite_Set_to_Itself_is_Permutation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8453_beb09c86f0 : ∀ (S : Type*) [Finite S] (f : S → S), Function.Surjective f → Function.Bijective f := by intro S _ f hf; exact Finite.surjective_iff_bijective.mp hf
