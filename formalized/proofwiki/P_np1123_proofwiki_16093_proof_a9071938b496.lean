module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power of Complex Conjugate is Complex Conjugate of Power\"", "url": "https://proofwiki.org/wiki/Power_of_Complex_Conjugate_is_Complex_Conjugate_of_Power"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-cj3rh_z1.lean"], "exit": 0}, "proof_sha256": "a9071938b4964a6da406ac58fc1dffa9c51446176eb4a3cdbc793b2cbae62603", "stored_at": "2026-11-24T12:00:33+00:00"}
-/

public section

/--
Let $z \in \C$ be a [[Definition:Complex Number|complex number]].
Let $\overline z$ denote the [[Definition:Complex Conjugate|complex conjugate]] of $z$.
Let $n \in \Z_{\ge 0}$ be a [[Definition:Positive Integer|positive integer]].
Then:
:$\overline {z^n} = \left({\overline z}\right)^n$

Citation: {"source": "ProofWiki, \"Power of Complex Conjugate is Complex Conjugate of Power\"", "url": "https://proofwiki.org/wiki/Power_of_Complex_Conjugate_is_Complex_Conjugate_of_Power", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16093_8df30b17d6 : ∀ (z : ℂ) (n : ℕ), 0 < n →
    let conjugate (w : ℂ) : ℂ := ⟨w.re, -w.im⟩
    conjugate (z ^ n) = (conjugate z) ^ n := by
  intro z n _; exact star_pow z n
