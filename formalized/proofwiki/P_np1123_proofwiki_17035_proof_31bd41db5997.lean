module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Difference of Two Sixth Powers\"", "url": "https://proofwiki.org/wiki/Difference_of_Two_Sixth_Powers"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9lp4lt3s.lean"], "exit": 0}, "proof_sha256": "31bd41db5997a555161375b14e608ab7154a91e70deb38bd7a8cd44e9f86c320", "stored_at": "2026-11-24T12:00:34+00:00"}
-/

public section

/--
:$x^6 - y^6 = \paren {x - y} \paren {x + y} \paren {x^2 + x y + y^2} \paren {x^2 - x y + y^2}$

Citation: {"source": "ProofWiki, \"Difference of Two Sixth Powers\"", "url": "https://proofwiki.org/wiki/Difference_of_Two_Sixth_Powers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17035_2f0dbf84ea : ∀ (R : Type*) [CommRing R] (x y : R), x ^ 6 - y ^ 6 = (x - y) * (x + y) * (x ^ 2 + x * y + y ^ 2) * (x ^ 2 - x * y + y ^ 2) := by
  intro R
  intros
  ring
