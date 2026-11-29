module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closed Form for Tetrahedral Numbers\"", "url": "https://proofwiki.org/wiki/Closed_Form_for_Tetrahedral_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-seuy0eq3.lean"], "exit": 0}, "proof_sha256": "4ee3c10330523cd0013a65eb44aaeed85651b7528a57df2782dc79ae8ca4eba1", "stored_at": "2026-11-24T15:00:55+00:00"}
-/

public section

/--
The [[Definition:Closed-Form Expression|closed-form expression]] for the $n$th [[Definition:Tetrahedral Number|tetrahedral number]] is:
:$H_n = \dfrac {n \paren {n + 1} \paren {n + 2} } 6$

Citation: {"source": "ProofWiki, \"Closed Form for Tetrahedral Numbers\"", "url": "https://proofwiki.org/wiki/Closed_Form_for_Tetrahedral_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13397_9fd6a91cb1 : ∀ n : ℕ, Nat.choose (n + 2) 3 = n * (n + 1) * (n + 2) / 6 := by
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.choose_eq_factorial_div_factorial (by omega : 3 ≤ n + 1 + 2)]
    simp [Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
      Nat.mul_div_mul_left, Nat.factorial_pos]
