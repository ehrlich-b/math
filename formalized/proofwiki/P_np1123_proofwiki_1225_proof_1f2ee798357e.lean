module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"External Angle of Triangle Greater than Internal Opposite\"", "url": "https://proofwiki.org/wiki/External_Angle_of_Triangle_Greater_than_Internal_Opposite"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-x3ylvvbx.lean"], "exit": 0}, "proof_sha256": "1f2ee798357e8428b292316e899e66550ad7054a1daf271639152f2fd43a0609", "stored_at": "2026-11-24T12:00:39+00:00"}
-/

public section

/--
The [[Definition:External Angle|external angle]] of a [[Definition:Triangle (Geometry)|triangle]] is greater than either of the [[Definition:Opposite (in Triangle)|opposite]] [[Definition:Internal Angle|internal angles]].
{{:Euclid:Proposition/I/16}}

Citation: {"source": "ProofWiki, \"External Angle of Triangle Greater than Internal Opposite\"", "url": "https://proofwiki.org/wiki/External_Angle_of_Triangle_Greater_than_Internal_Opposite", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1225_e55458d4c4 : ∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c → a + b + c = Real.pi → Real.pi - a > b ∧ Real.pi - a > c := by
  rintro a b c ha hb hc hsum
  constructor <;> linarith
