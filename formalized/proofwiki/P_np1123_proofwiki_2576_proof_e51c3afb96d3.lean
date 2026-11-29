module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rational Addition is Closed\"", "url": "https://proofwiki.org/wiki/Rational_Addition_is_Closed"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9_lpeat0.lean"], "exit": 0}, "proof_sha256": "e51c3afb96d33e58627b3770261b27d11fce6911e23239306dff5b79d27a513b", "stored_at": "2026-11-24T15:01:03+00:00"}
-/

public section

/--
The operation of [[Definition:Rational Addition|addition]] on the [[Definition:Set|set]] of [[Definition:Rational Number|rational numbers]] $\Q$ is [[Definition:Well-Defined Operation|well-defined]] and [[Definition:Closed Algebraic Structure|closed]]:
:$\forall x, y \in \Q: x + y \in \Q$

Citation: {"source": "ProofWiki, \"Rational Addition is Closed\"", "url": "https://proofwiki.org/wiki/Rational_Addition_is_Closed", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2576_6362ad9cf4 : ∀ x y : ℝ, x ∈ Set.range (fun q : ℚ => (q : ℝ)) → y ∈ Set.range (fun q : ℚ => (q : ℝ)) → x + y ∈ Set.range (fun q : ℚ => (q : ℝ)) := by
  rintro x y ⟨q, rfl⟩ ⟨r, rfl⟩
  exact ⟨q + r, by simp⟩
