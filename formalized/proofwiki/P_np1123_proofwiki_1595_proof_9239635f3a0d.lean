module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Rational Numbers and SFCFs are Equivalent\"", "url": "https://proofwiki.org/wiki/Rational_Numbers_and_SFCFs_are_Equivalent"}
Model: gpt-6-luna
Run ID: chunk-1124-062703-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-xm_xmo3_.lean"], "exit": 0}, "proof_sha256": "9239635f3a0dd3d308387b95666b3dcd017f283b7c0f62abd50c9186b6006b06", "stored_at": "2026-11-24T12:00:46+00:00"}
-/

public section

/--
Every [[Definition:Simple Finite Continued Fraction|simple finite continued fraction]] has a [[Definition:Rational Number|rational]] [[Definition:Value of Continued Fraction|value]].
Conversely, every [[Definition:Rational Number|rational number]] can be expressed as a [[Definition:Simple Finite Continued Fraction|simple finite continued fraction]].

Citation: {"source": "ProofWiki, \"Rational Numbers and SFCFs are Equivalent\"", "url": "https://proofwiki.org/wiki/Rational_Numbers_and_SFCFs_are_Equivalent", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1595_d13b6e62b9 : ∀ x : ℝ, (GenContFract.of x).Terminates ↔ ∃ q : ℚ, x = (q : ℝ) := fun x => GenContFract.terminates_iff_rat x
