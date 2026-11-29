module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence of Digital Root\"", "url": "https://proofwiki.org/wiki/Existence_of_Digital_Root"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4s79f1ht.lean"], "exit": 0}, "proof_sha256": "cf745d8eba0e78d4d9eb7d9618a92e5821eab2150dadae13960493174e7d0a3e", "stored_at": "2026-11-24T14:00:30+00:00"}
-/

public section

/--
Let $n \in \N$ be a [[Definition:Natural Number|natural number]].
Let $b \in \N$ such that $b \ge 2$ also be a [[Definition:Natural Number|natural number]].
Let $n$ be expressed in [[Definition:Number Base|base $b$]].
Then the [[Definition:Digital Root|digital root]] [[Definition:Number Base|base $b$]] exists for $n$.

Citation: {"source": "ProofWiki, \"Existence of Digital Root\"", "url": "https://proofwiki.org/wiki/Existence_of_Digital_Root", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12276_d4d5e24831 : ∀ (n b : ℕ), 2 ≤ b → ∃ d : ℕ, d < b ∧ (n = 0 ↔ d = 0) ∧ (n ≠ 0 → d % (b - 1) = n % (b - 1)) := by
  intro n b hb
  by_cases hn : n = 0
  · refine ⟨0, by omega, by simp [hn], by simp [hn]⟩
  · have hm : 0 < b - 1 := by omega
    by_cases hr : n % (b - 1) = 0
    · refine ⟨b - 1, by omega, ?_, ?_⟩
      · constructor
        · intro h
          exact (hn h).elim
        · intro h
          omega
      · simp [hr]
    · refine ⟨n % (b - 1), ?_, ?_, ?_⟩
      · have hmod := Nat.mod_lt n hm
        omega
      · constructor
        · intro h
          exact (hn h).elim
        · intro h
          exact (hr h).elim
      · simp
