module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Radius of Convergence of Power Series Expansion for Cosine Function\"", "url": "https://proofwiki.org/wiki/Radius_of_Convergence_of_Power_Series_Expansion_for_Cosine_Function"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8ghij1m3.lean"], "exit": 0}, "proof_sha256": "7d571b3fc9f78e70d75cbc7a1546bc8076fe150b2629ce010e68b7b801557e75", "stored_at": "2026-11-24T16:01:03+00:00"}
-/

public section

/--
The [[Definition:Cosine Function|cosine function]] has the [[Definition:Complex Power Series|complex power series expansion]]:
{{begin-eqn}}
{{eqn | l = C \paren z
      | r = \sum_{n \mathop = 0}^\infty \paren {-1}^n \frac {z^{2 n} } {\paren {2 n}!}
      | c =
}}
{{eqn | r = 1 - \frac {z^2} {2!} + \frac {z^4} {4!} - \frac {z^6} {6!} + \cdots
      | c =
}}
{{end-eqn}}
which is the [[Definition:Complex Power Series|power series expansion]] of the [[Definition:Cosine Function|cosine function]].
This is valid for all $z \in \C$.

Citation: {"source": "ProofWiki, \"Radius of Convergence of Power Series Expansion for Cosine Function\"", "url": "https://proofwiki.org/wiki/Radius_of_Convergence_of_Power_Series_Expansion_for_Cosine_Function", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16228_cfc837c8f0 : ∀ z : ℂ, Complex.cos z = ∑' n : ℕ, (-1 : ℂ)^n * z^(2*n) / (Nat.factorial (2*n)) := by
  exact Complex.cos_eq_tsum
