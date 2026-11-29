module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power Function is Monotone/Rational Number\"", "url": "https://proofwiki.org/wiki/Power_Function_is_Monotone/Rational_Number"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-sjy9scnr.lean"], "exit": 0}, "proof_sha256": "aeaccaf3c64a37cc254d5f8225410a844f33f84a553b04753bc0584cef597581", "stored_at": "2026-11-24T17:00:43+00:00"}
-/

public section

/--
Let $a \in \R_{>0}$.
Let $f: \Q \to \R$ be the [[Definition:Real-Valued Function|real-valued function]] defined as:
:$\map f r = a^r$
where $a^r$ denotes [[Definition:Rational Power|$a$ to the power of $r$]].
Then $f$ is [[Definition:Monotone Real Function|monotone]].
Further, $f$ is [[Definition:Strictly Monotone Real Function|strictly monotone]] unless $a = 1$.

Citation: {"source": "ProofWiki, \"Power Function is Monotone/Rational Number\"", "url": "https://proofwiki.org/wiki/Power_Function_is_Monotone/Rational_Number", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12229_9f086163b3 : ∀ a : ℝ, 0 < a →
  (Monotone (fun r : ℚ => a ^ (r : ℝ)) ∨ Antitone (fun r : ℚ => a ^ (r : ℝ))) ∧
  (a ≠ 1 → StrictMono (fun r : ℚ => a ^ (r : ℝ)) ∨ StrictAnti (fun r : ℚ => a ^ (r : ℝ))) := by
  intro a ha
  rcases le_total a 1 with h | h
  · refine ⟨Or.inr (fun x y hxy =>
      Real.rpow_le_rpow_of_exponent_ge ha h (by exact_mod_cast hxy)), ?_⟩
    intro hne
    exact Or.inr (fun x y hxy =>
      Real.rpow_lt_rpow_of_exponent_gt ha (lt_of_le_of_ne h hne) (by exact_mod_cast hxy))
  · refine ⟨Or.inl (fun x y hxy =>
      Real.rpow_le_rpow_of_exponent_le h (by exact_mod_cast hxy)), ?_⟩
    intro hne
    exact Or.inl (fun x y hxy =>
      Real.rpow_lt_rpow_of_exponent_lt (lt_of_le_of_ne h hne.symm) (by exact_mod_cast hxy))
