module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Polynomial over Field has Finitely Many Roots\"", "url": "https://proofwiki.org/wiki/Polynomial_over_Field_has_Finitely_Many_Roots"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-n17852p7.lean"], "exit": 0}, "proof_sha256": "9380db25fbc14a0ca158388b9be62392b8aa330457675d247f54fd9fee8ba6e6", "stored_at": "2026-11-24T14:00:32+00:00"}
-/

public section

/--
Let $F$ be a [[Definition:Field (Abstract Algebra)|field]].
Let $F \left[{x}\right]$ be the [[Definition:Ring of Polynomial Functions|ring of polynomial functions]] in the indeterminate $x$.
If $p \in F \left[{x}\right]$ be non-[[Definition:Null Polynomial over Ring|null]], then $p$ has finitely many roots in $F$.

Citation: {"source": "ProofWiki, \"Polynomial over Field has Finitely Many Roots\"", "url": "https://proofwiki.org/wiki/Polynomial_over_Field_has_Finitely_Many_Roots", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3173_ce3c8c863e : ∀ (F : Type*) [Field F] (p : Polynomial F), p ≠ 0 → {x : F | p.eval x = 0}.Finite := by
  intro F _ p hp
  apply (Polynomial.rootSet_finite p F).subset
  intro x hx
  rw [Polynomial.mem_rootSet_of_ne hp]
  simpa using hx
