module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Division Theorem/Positive Divisor/Uniqueness/Proof 3\"", "url": "https://proofwiki.org/wiki/Division_Theorem/Positive_Divisor/Uniqueness/Proof_3"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zdsabknh.lean"], "exit": 0}, "proof_sha256": "2484e9faa213afb938a4954fc67e49a5bb2cc4acea1e549c60402f24fb5344fd", "stored_at": "2026-11-24T15:01:12+00:00"}
-/

public section

/--
For every pair of [[Definition:Integer|integers]] $a, b$ where $b > 0$, the [[Definition:Integer|integers]] $q, r$ such that $a = q b + r$ and $0 \le r < b$ are [[Definition:Unique|unique]]:
:$\forall a, b \in \Z, b > 0: \exists! q, r \in \Z: a = q b + r, 0 \le r < b$

Citation: {"source": "ProofWiki, \"Division Theorem/Positive Divisor/Uniqueness/Proof 3\"", "url": "https://proofwiki.org/wiki/Division_Theorem/Positive_Divisor/Uniqueness/Proof_3", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8250_23e6c3e24d : ∀ a b : ℤ, 0 < b → ∃! p : ℤ × ℤ, a = p.1 * b + p.2 ∧ 0 ≤ p.2 ∧ p.2 < b := by
  intro a b hb
  have hb0 : b ≠ 0 := ne_of_gt hb
  refine ⟨(a / b, a % b), ?_, ?_⟩
  · constructor
    · calc
        a = a % b + b * (a / b) := (Int.emod_add_mul_ediv a b).symm
        _ = (a / b) * b + a % b := by ring
    · exact ⟨Int.emod_nonneg _ hb0, by
        simpa [abs_of_pos hb] using Int.emod_lt_abs _ hb0⟩
  · intro q hq
    have hq' : q.2 + b * q.1 = a ∧ 0 ≤ q.2 ∧ q.2 < |b| := by
      refine ⟨?_, hq.2.1, ?_⟩
      · calc
          q.2 + b * q.1 = q.1 * b + q.2 := by ring
          _ = a := hq.1.symm
      · simpa [abs_of_pos hb] using hq.2.2
    have hqdiv := (Int.ediv_emod_unique'' hb0).2 hq'
    exact Prod.ext hqdiv.1.symm hqdiv.2.symm
