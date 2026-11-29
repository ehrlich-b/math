module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Polynomials in Integers is Unique Factorization Domain\"", "url": "https://proofwiki.org/wiki/Polynomials_in_Integers_is_Unique_Factorization_Domain"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-xe75v8ho.lean"], "exit": 0}, "proof_sha256": "a4a58b51e4f7bc1cc953d0366560a9359e0f915ec00b2c304cabfc5dd4586c48", "stored_at": "2026-11-24T14:00:24+00:00"}
-/

public section

/--
Let $\Z \sqbrk X$ be the [[Definition:Ring of Polynomials in Ring Element|ring of polynomials]] in $X$ over $\Z$.
Then $\Z \sqbrk X$ is a [[Definition:Unique Factorization Domain|unique factorization domain]].

Citation: {"source": "ProofWiki, \"Polynomials in Integers is Unique Factorization Domain\"", "url": "https://proofwiki.org/wiki/Polynomials_in_Integers_is_Unique_Factorization_Domain", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17260_0ec8a29307 : UniqueFactorizationMonoid (Polynomial ℤ) := by
  infer_instance
