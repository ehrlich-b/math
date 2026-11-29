module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Multiplication of Polynomials is Associative\"", "url": "https://proofwiki.org/wiki/Multiplication_of_Polynomials_is_Associative"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-b4u27ew6.lean"], "exit": 0}, "proof_sha256": "25ebe4f8c37c2fc823cf5821e28dad0b5010353d2aece26410d4db75d8ec79c8", "stored_at": "2026-11-24T16:00:54+00:00"}
-/

public section

/--
[[Definition:Multiplication of Polynomial Forms|Multiplication of polynomials]] is [[Definition:Associative|associative]].

Citation: {"source": "ProofWiki, \"Multiplication of Polynomials is Associative\"", "url": "https://proofwiki.org/wiki/Multiplication_of_Polynomials_is_Associative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2604_ea6486c1ea : ∀ {R : Type*} [Semiring R] (p q r : Polynomial R), (p * q) * r = p * (q * r) := by
  intros
  exact mul_assoc _ _ _
