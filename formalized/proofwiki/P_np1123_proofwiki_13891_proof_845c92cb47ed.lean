module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cyclic Permutation of 3-Digit Multiple of 37\"", "url": "https://proofwiki.org/wiki/Cyclic_Permutation_of_3-Digit_Multiple_of_37"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-q6pf6nb9.lean"], "exit": 0}, "proof_sha256": "845c92cb47ed7ae020f42cfaee35c3449c329550973284deccc8b436e69a76f8", "stored_at": "2026-11-24T15:00:59+00:00"}
-/

public section

/--
Let $n$ be a [[Definition:Digit|$3$-digit]] [[Definition:Multiple of Integer|multiple]] of $37$.
Let $m$ be an [[Definition:Integer|integer]] formed by [[Definition:Cyclic Permutation|cyclically permuting]] the [[Definition:Digit|digits]] of $n$.
Then $m$ is also a [[Definition:Multiple of Integer|multiple]] of $37$.

Citation: {"source": "ProofWiki, \"Cyclic Permutation of 3-Digit Multiple of 37\"", "url": "https://proofwiki.org/wiki/Cyclic_Permutation_of_3-Digit_Multiple_of_37", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13891_8c6293f0a0 : ∀ (n m a b c : ℕ), 0 < a → a < 10 → b < 10 → c < 10 → n = 100 * a + 10 * b + c → 37 ∣ n → (m = n ∨ m = 100 * b + 10 * c + a ∨ m = 100 * c + 10 * a + b) → 37 ∣ m := by
  intro n m a b c ha ha10 hb10 hc10 hn hdiv hrot
  rcases hdiv with ⟨k, hk⟩
  rcases hrot with h | h | h
  · rw [h]
    exact ⟨k, hk⟩
  · rw [h]
    exact ⟨10 * k - 27 * a, by omega⟩
  · rw [h]
    exact ⟨100 * k - 270 * a - 27 * b, by omega⟩
