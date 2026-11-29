module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Group of Order Prime Squared is Abelian\"", "url": "https://proofwiki.org/wiki/Group_of_Order_Prime_Squared_is_Abelian"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8ng3smvt.lean"], "exit": 0}, "proof_sha256": "7bbe3e34e9e11c64706a4bd16a218fd6053ed0fb4f9c4773bd2e44674f29158b", "stored_at": "2026-11-24T15:01:11+00:00"}
-/

public section

/--
A [[Definition:Group|group]] whose [[Definition:Order of Structure|order]] is the [[Definition:Square Number|square]] of a [[Definition:Prime Number|prime]] is [[Definition:Abelian Group|abelian]].

Citation: {"source": "ProofWiki, \"Group of Order Prime Squared is Abelian\"", "url": "https://proofwiki.org/wiki/Group_of_Order_Prime_Squared_is_Abelian", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_814_2f8f26b466 : ∀ (G : Type*) [Group G] [Fintype G] (p : ℕ), p.Prime → Fintype.card G = p ^ 2 → ∀ a b : G, a * b = b * a := by
  intro G _ _ p hp hcard
  exact (@IsPGroup.isMulCommutative_of_card_eq_prime_sq p G inferInstance (Fact.mk hp)
    (by simpa only [Nat.card_eq_fintype_card] using hcard)).is_comm.comm
