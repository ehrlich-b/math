module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"P-adic Valuation of Rational Number is Well Defined\"", "url": "https://proofwiki.org/wiki/P-adic_Valuation_of_Rational_Number_is_Well_Defined"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-62e0kduv.lean"], "exit": 0}, "proof_sha256": "a8e657fb275254c36b3d7d0f066a61592d0cdd173be5b78bf2b4b8266df7ebee", "stored_at": "2026-11-24T13:00:28+00:00"}
-/

public section

/--
The [[Definition:P-adic Valuation/Rational Numbers|$p$-adic valuation]]:
: $\nu_p: \Q \to \Z \cup \left\{{+\infty}\right\}$
is [[Definition:Well-Defined Operation|well defined]].

Citation: {"source": "ProofWiki, \"P-adic Valuation of Rational Number is Well Defined\"", "url": "https://proofwiki.org/wiki/P-adic_Valuation_of_Rational_Number_is_Well_Defined", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4541_1417f791c3 : ∀ (p : ℕ), Nat.Prime p → ∀ (a b c d : ℤ), b ≠ 0 → d ≠ 0 → (a : ℚ) / b = (c : ℚ) / d → (let ν : ℚ → WithTop ℤ := fun q => if q = 0 then ⊤ else (padicValRat p q : WithTop ℤ); ν ((a : ℚ) / b) = ν ((c : ℚ) / d)) := by
  intro p hp a b c d hb hd h
  rw [h]
