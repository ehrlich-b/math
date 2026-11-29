module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence of Group of Finite Order\"", "url": "https://proofwiki.org/wiki/Existence_of_Group_of_Finite_Order"}
Model: gpt-6-luna
Run ID: chunk-1124-055918-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7a4fldpb.lean"], "exit": 0}, "proof_sha256": "0a8fcd723cbd75025d9b58960a04a39106c93fbe1dabe07b81932ae93e3547f4", "stored_at": "2026-11-24T12:00:38+00:00"}
-/

public section

/--
Let $n \in \Z_{>0}$.
Then there exists at least one [[Definition:Group|group]] whose [[Definition:Order of Structure|order]] is $n$.

Citation: {"source": "ProofWiki, \"Existence of Group of Finite Order\"", "url": "https://proofwiki.org/wiki/Existence_of_Group_of_Finite_Order", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8455_be8873ca1a : ∀ n : ℕ, 0 < n → ∃ (G : Type) (_ : Group G), Nat.card G = n := by
  intro n hn
  refine ⟨Multiplicative (ZMod n), inferInstance, ?_⟩
  have e : Multiplicative (ZMod n) ≃ ZMod n := Equiv.refl _
  exact (Nat.card_congr e).trans (Nat.card_zmod n)
