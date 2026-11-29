module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Number of Modified Perfect Faro Shuffles to return Deck of Cards to Original Order\"", "url": "https://proofwiki.org/wiki/Number_of_Modified_Perfect_Faro_Shuffles_to_return_Deck_of_Cards_to_Original_Order"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8sfbgkwm.lean"], "exit": 0}, "proof_sha256": "5dc357abaebab61813d28ae88128707d1b30cc8a7aa472be7b4c3e0e65ae7b00", "stored_at": "2026-11-24T15:01:01+00:00"}
-/

public section

/--
Let $D$ be a [[Definition:Deck of Cards|deck]] of $2 m$ [[Definition:Card|cards]].
Let $D$ be given a [[Definition:Sequence|sequence]] of [[Definition:Modified Perfect Faro Shuffle|modified perfect faro shuffles]].
Then the [[Definition:Card|cards]] of $D$ will return to their original [[Definition:Order of Cards|order]] after $n$ such [[Definition:Shuffle|shuffles]], where:
:$2^n \equiv 1 \pmod {2 m + 1}$

Citation: {"source": "ProofWiki, \"Number of Modified Perfect Faro Shuffles to return Deck of Cards to Original Order\"", "url": "https://proofwiki.org/wiki/Number_of_Modified_Perfect_Faro_Shuffles_to_return_Deck_of_Cards_to_Original_Order", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17022_2c40f7db4b : ∀ (m n : ℕ), 2 ^ n % (2 * m + 1) = 1 → ∀ i : Fin (2 * m), (2 ^ n * (i.val + 1)) % (2 * m + 1) = i.val + 1 := by
  intro m n h i
  have hi : i.val + 1 < 2 * m + 1 := by
    have := i.isLt
    omega
  calc
    (2 ^ n * (i.val + 1)) % (2 * m + 1) =
        ((2 ^ n % (2 * m + 1)) * ((i.val + 1) % (2 * m + 1))) % (2 * m + 1) := by
          rw [Nat.mul_mod]
    _ = (1 * (i.val + 1)) % (2 * m + 1) := by
          rw [h, Nat.mod_eq_of_lt hi]
    _ = i.val + 1 := by
          simp [Nat.mod_eq_of_lt hi]
