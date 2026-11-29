module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Golden Mean is Irrational\"", "url": "https://proofwiki.org/wiki/Golden_Mean_is_Irrational"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-e46gij2n.lean"], "exit": 0}, "proof_sha256": "d54b7cb4c265d48a021797957c81d834f7c852be872ae4285d0f83c0b81b2125", "stored_at": "2026-11-24T12:00:39+00:00"}
-/

public section

/--
The [[Definition:Golden Mean|golden mean]] $\phi$ is [[Definition:Irrational Number|irrational]].

Citation: {"source": "ProofWiki, \"Golden Mean is Irrational\"", "url": "https://proofwiki.org/wiki/Golden_Mean_is_Irrational", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12277_b9fc106c5d : Irrational ((1 + Real.sqrt 5) / 2) := by
  exact Real.goldenRatio_irrational
