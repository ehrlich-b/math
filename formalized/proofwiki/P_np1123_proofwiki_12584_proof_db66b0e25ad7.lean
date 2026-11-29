module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Product of Number by its Rising Factorial\"", "url": "https://proofwiki.org/wiki/Product_of_Number_by_its_Rising_Factorial"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-umywu77r.lean"], "exit": 0}, "proof_sha256": "db66b0e25ad7c6db0dea71240a35bfc2906b67b8e91cbc598838eff975854778", "stored_at": "2026-11-24T15:01:16+00:00"}
-/

public section

/--
Let $x^{\overline n}$ denote the [[Definition:Rising Factorial|$n$th rising factorial power]] of $x$.
Then:
:$x x^{\overline n} = x^{\overline {n + 1} } - n x^{\overline n}$

Citation: {"source": "ProofWiki, \"Product of Number by its Rising Factorial\"", "url": "https://proofwiki.org/wiki/Product_of_Number_by_its_Rising_Factorial", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12584_98f5b0ad41 : ∀ {R : Type*} [CommRing R] (x : R) (n : ℕ), x * ∏ i ∈ Finset.range n, (x + (i : R)) = (∏ i ∈ Finset.range (n + 1), (x + (i : R))) - (n : R) * ∏ i ∈ Finset.range n, (x + (i : R)) := by intro R _ x n; rw [Finset.prod_range_succ]; ring
