module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sub-Basis for Real Number Line\"", "url": "https://proofwiki.org/wiki/Sub-Basis_for_Real_Number_Line"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-leznv57z.lean"], "exit": 0}, "proof_sha256": "06c0b3c8d281749e2ca884460f273915fe1141fd5f0b09becd3dbffe71987534", "stored_at": "2026-11-24T17:00:44+00:00"}
-/

public section

/--
Let the [[Definition:Real Number Line|real number line]] $\R$ be considered as a [[Definition:Topology|topology]] under the [[Definition:Euclidean Metric on Real Number Line|usual (Euclidean) metric]].
Then:
:$\mathcal B := \left\{{\left({-\infty \,.\,.\, a}\right), \left({b \,.\,.\, \infty}\right): a, b \in \R}\right\}$ is a [[Definition:Sub-Basis|sub-basis]] for $\R$.

Citation: {"source": "ProofWiki, \"Sub-Basis for Real Number Line\"", "url": "https://proofwiki.org/wiki/Sub-Basis_for_Real_Number_Line", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1410_88e356501f : TopologicalSpace.generateFrom ({s : Set ℝ | ∃ a : ℝ, s = Set.Iio a} ∪ {s : Set ℝ | ∃ b : ℝ, s = Set.Ioi b}) = (inferInstance : TopologicalSpace ℝ) := by
  have htop : (inferInstance : TopologicalSpace ℝ) = Preorder.topology ℝ :=
    OrderTopology.topology_eq_generate_intervals
  rw [htop, Preorder.topology]
  congr 1
  ext s
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  aesop
