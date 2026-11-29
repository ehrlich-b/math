module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Greatest Common Divisor is Associative\"", "url": "https://proofwiki.org/wiki/Greatest_Common_Divisor_is_Associative"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-iwy70vg9.lean"], "exit": 0}, "proof_sha256": "e521b84de37bf0c81072a8c052c0d356ff71532b31fe2985e761a217d0f508b9", "stored_at": "2026-11-24T16:01:10+00:00"}
-/

public section

/--
Let $a, b, c \in \Z$.
Then:
:$\gcd \left\{ {a, \gcd \left\{{b, c}\right\} }\right\} = \gcd \left\{ {\gcd \left\{{a, b}\right\}, c}\right\}$
where $\gcd$ denotes the [[Definition:Greatest Common Divisor of Integers|greatest common divisor]].

Citation: {"source": "ProofWiki, \"Greatest Common Divisor is Associative\"", "url": "https://proofwiki.org/wiki/Greatest_Common_Divisor_is_Associative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12210_4d4b65f518 : ∀ a b c : ℤ, Int.gcd a (Int.gcd b c) = Int.gcd (Int.gcd a b) c := by intro a b c; exact (Int.gcd_assoc a b c).symm
