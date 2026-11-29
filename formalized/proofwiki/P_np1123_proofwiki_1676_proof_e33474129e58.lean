module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Maximum Function is Primitive Recursive\"", "url": "https://proofwiki.org/wiki/Maximum_Function_is_Primitive_Recursive"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-wbrqxvjs.lean"], "exit": 0}, "proof_sha256": "e33474129e586145caec8f826074516b9e1fcec05c69eb5b0fa5c43253f3a574", "stored_at": "2026-11-24T13:00:38+00:00"}
-/

public section

/--
The [[Definition:Max Operation|maximum function]] $\max: \N^2 \to \N$, defined as:
:$\max \left({n, m}\right) = \begin{cases}
m: & n \le m \\
n: & m \le n
\end{cases}$
is [[Definition:Primitive Recursive Function|primitive recursive]].

Citation: {"source": "ProofWiki, \"Maximum Function is Primitive Recursive\"", "url": "https://proofwiki.org/wiki/Maximum_Function_is_Primitive_Recursive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1676_96ff726b97 : Primrec₂ Nat.max := Primrec.nat_max
