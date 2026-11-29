module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Integers are Coprime iff Powers are Coprime\"", "url": "https://proofwiki.org/wiki/Integers_are_Coprime_iff_Powers_are_Coprime"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-bxscuow5.lean"], "exit": 0}, "proof_sha256": "71e77c0848e17564aeeb239ca32f5f140e040e11af4326282d8bbdfae778e957", "stored_at": "2026-11-24T16:01:09+00:00"}
-/

public section

/--
Let $a, b \in \Z$ be [[Definition:Integer|integers]].
Then:
:$a \perp b \iff \forall n \in \N: a^n \perp b^n$
That is, two [[Definition:Integer|integers]] are [[Definition:Coprime Integers|coprime]] {{iff}} all their [[Definition:Integer Power|positive integer powers]] are [[Definition:Coprime Integers|coprime]].

Citation: {"source": "ProofWiki, \"Integers are Coprime iff Powers are Coprime\"", "url": "https://proofwiki.org/wiki/Integers_are_Coprime_iff_Powers_are_Coprime", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10477_b01931acdb : ∀ (a b : ℤ), Nat.Coprime a.natAbs b.natAbs ↔ ∀ n : ℕ, 0 < n → Nat.Coprime (a ^ n).natAbs (b ^ n).natAbs := by
  intro a b
  constructor
  · intro hab n hn
    rw [Int.natAbs_pow, Int.natAbs_pow]
    exact hab.pow n n
  · intro h
    simpa using h 1 (by decide)
