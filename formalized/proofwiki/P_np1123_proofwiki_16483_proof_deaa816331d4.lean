module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Group of Prime Order p has p-1 Elements of Order p\"", "url": "https://proofwiki.org/wiki/Group_of_Prime_Order_p_has_p-1_Elements_of_Order_p"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-1hm97lwt.lean"], "exit": 0}, "proof_sha256": "deaa816331d4e74566ac9b0e7560ecc0da74b25f29f4bdd372b47aea850d8e72", "stored_at": "2026-11-24T15:01:00+00:00"}
-/

public section

/--
Let $p$ be a [[Definition:Prime Number|prime number]].
Let $G$ be a [[Definition:Group|group]] with [[Definition:Identity Element|identity]] $e$ whose [[Definition:Order of Structure|order]] is $p$.
Then $G$ has $p - 1$ [[Definition:Element|elements]] of [[Definition:Order of Group Element|order]] $p$.

Citation: {"source": "ProofWiki, \"Group of Prime Order p has p-1 Elements of Order p\"", "url": "https://proofwiki.org/wiki/Group_of_Prime_Order_p_has_p-1_Elements_of_Order_p", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16483_3aa7d28496 : ∀ (p : ℕ), p.Prime → ∀ (G : Type*) [Group G] [Fintype G], Fintype.card G = p → Fintype.card {g : G // orderOf g = p} = p - 1 := by
  intro p hp G hGrp hFin hG
  classical
  have horder (g : G) : orderOf g = p ↔ g ≠ (1 : G) := by
    constructor
    · intro hg h1
      exact hp.ne_one (by simpa [h1] using hg.symm)
    · intro hg
      have hd : orderOf g ∣ p := by
        rw [← hG]
        exact orderOf_dvd_card
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · exact False.elim (hg (orderOf_eq_one_iff.mp h))
      · exact h
  have hc : Fintype.card {g : G // orderOf g = p} =
      Fintype.card {g : G // g ≠ (1 : G)} := by
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl G) horder)
  rw [hc, Fintype.card_subtype_compl (p := fun g : G => g = (1 : G))]
  simp [hG]
