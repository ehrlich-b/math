module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Left Distributive Law for Natural Numbers\"", "url": "https://proofwiki.org/wiki/Left_Distributive_Law_for_Natural_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-iiqmq9xg.lean"], "exit": 0}, "proof_sha256": "4b8542fa8fc0b079003cbed535b0e0d197ce14aabf0d686e4640e8fbea3c0e37", "stored_at": "2026-11-24T13:00:28+00:00"}
-/

public section

/--
The operation of [[Definition:Natural Number Multiplication|multiplication]] is [[Definition:Left Distributive Operation|left distributive]] over [[Definition:Natural Number Addition|addition]] on the [[Definition:Set|set]] of [[Definition:Natural Numbers|natural numbers]] $\N$:
:$\forall x, y, n \in \N_{> 0}: n \times \paren {x + y} = \paren {n \times x} + \paren {n \times y}$

Citation: {"source": "ProofWiki, \"Left Distributive Law for Natural Numbers\"", "url": "https://proofwiki.org/wiki/Left_Distributive_Law_for_Natural_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5037_34cc4fd928 : ∀ x y n : ℕ, 0 < x → 0 < y → 0 < n → n * (x + y) = n * x + n * y := by
  exact fun x y n _ _ _ => Nat.mul_add n x y
