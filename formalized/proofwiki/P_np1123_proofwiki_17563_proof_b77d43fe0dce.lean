module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set of Strictly Positive Real Numbers has no Smallest Element\"", "url": "https://proofwiki.org/wiki/Set_of_Strictly_Positive_Real_Numbers_has_no_Smallest_Element"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-e24g2ive.lean"], "exit": 0}, "proof_sha256": "b77d43fe0dce446a92fcf55ccd3e8098517114225ff068ab6623b9fc37ebbe90", "stored_at": "2026-11-24T14:00:24+00:00"}
-/

public section

/--
Let $\R_{>0}$ denote the [[Definition:Strictly Positive Real Number|set of strictly positive real numbers]].
Then $\R_{>0}$ has no [[Definition:Smallest Element|smallest element]].

Citation: {"source": "ProofWiki, \"Set of Strictly Positive Real Numbers has no Smallest Element\"", "url": "https://proofwiki.org/wiki/Set_of_Strictly_Positive_Real_Numbers_has_no_Smallest_Element", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17563_fffe40860b : ¬ ∃ x : ℝ, 0 < x ∧ ∀ y : ℝ, 0 < y → x ≤ y := by
  rintro ⟨x, hx, hmin⟩
  have hle := hmin (x / 2) (by positivity)
  linarith
