module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Lattice of Power Set is Arithmetic\"", "url": "https://proofwiki.org/wiki/Lattice_of_Power_Set_is_Arithmetic"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8us3z5gp.lean"], "exit": 0}, "proof_sha256": "cad72f56c09eea5e91c6832cab43a650d823a1847afeca7b9afbbe62c27411da", "stored_at": "2026-11-24T16:01:01+00:00"}
-/

public section

/--
Let $X$ be a [[Definition:Set|set]].
Let $P = \left({\mathcal P\left({X}\right), \cup, \cap, \subseteq}\right)$ be a [[Definition:Lattice|lattice]] of [[Definition:Power Set|power set]].
Then $P$ is [[Definition:Arithmetic Ordered Set|arithmetic]].

Citation: {"source": "ProofWiki, \"Lattice of Power Set is Arithmetic\"", "url": "https://proofwiki.org/wiki/Lattice_of_Power_Set_is_Arithmetic", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14258_e7a216dde6 : ∀ (X : Type u), IsCompactlyGenerated (Set X) := fun _ => inferInstance
