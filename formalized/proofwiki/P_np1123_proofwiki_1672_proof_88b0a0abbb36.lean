module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Exponentiation is Primitive Recursive\"", "url": "https://proofwiki.org/wiki/Exponentiation_is_Primitive_Recursive"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-to2w1l__.lean"], "exit": 0}, "proof_sha256": "88b0a0abbb36d138d26e95b1a7895a56b72320ae2d1fbacdda3e4e75450dbdbe", "stored_at": "2026-11-24T15:01:00+00:00"}
-/

public section

/--
The [[Definition:Function|function]] $\exp: \N^2 \to \N$, defined as:
:$\exp \left({n, m}\right) = n^m$
is [[Definition:Primitive Recursive Function|primitive recursive]].

Citation: {"source": "ProofWiki, \"Exponentiation is Primitive Recursive\"", "url": "https://proofwiki.org/wiki/Exponentiation_is_Primitive_Recursive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1672_6773a228a4 : Primrec (fun p : ℕ × ℕ => p.1 ^ p.2) :=
  Primrec₂.curry.mp ((Primrec₂.unpaired').1 Nat.Primrec.pow)
