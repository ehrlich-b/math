module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Metrizable Space is Hausdorff\"", "url": "https://proofwiki.org/wiki/Metrizable_Space_is_Hausdorff"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ank1cu0u.lean"], "exit": 0}, "proof_sha256": "74d7681315a511ab3a88b3d98e4236b280e2f31d2e56b16616ff9a2c686af0c8", "stored_at": "2026-11-24T14:00:30+00:00"}
-/

public section

/--
Let $T$ be a [[Definition:Metrizable Space|metrizable]] [[Definition:Topological Space|topological space]].
Then $T$ is a [[Definition:Hausdorff Space|$T_2$ (Hausdorff) space]].

Citation: {"source": "ProofWiki, \"Metrizable Space is Hausdorff\"", "url": "https://proofwiki.org/wiki/Metrizable_Space_is_Hausdorff", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10725_52e17d564f : ∀ (T : Type*) [MetricSpace T], T2Space T := by
  intro
  infer_instance
