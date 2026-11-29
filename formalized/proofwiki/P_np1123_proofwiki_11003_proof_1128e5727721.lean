module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Positive Integers under Usual Metric is Complete Metric Space\"", "url": "https://proofwiki.org/wiki/Positive_Integers_under_Usual_Metric_is_Complete_Metric_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-u49uia0j.lean"], "exit": 0}, "proof_sha256": "1128e572772113f597e6a2190d5b26962b0754c7dc830393f2130c6d2bdcbb15", "stored_at": "2026-11-24T13:00:37+00:00"}
-/

public section

/--
Let $\Z_{>0}$ be the [[Definition:Set|set]] of [[Definition:Strictly Positive Integer|(strictly) positive integers]].
Let $d: \Z_{>0} \times \Z_{>0} \to \R$ be the [[Definition:Euclidean Metric on Real Number Line|usual (Euclidean) metric]] on $\Z_{>0}$.
Then $\struct {\Z_{>0}, d}$ is a [[Definition:Complete Metric Space|complete metric space]].

Citation: {"source": "ProofWiki, \"Positive Integers under Usual Metric is Complete Metric Space\"", "url": "https://proofwiki.org/wiki/Positive_Integers_under_Usual_Metric_is_Complete_Metric_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11003_d65ac93632 : CompleteSpace {z : ℤ // 0 < z} := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff'.mp hu) 1 zero_lt_one
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) (fun n hn => ?_)⟩
  apply Subtype.ext
  by_contra hne
  exact (not_lt_of_ge (by simpa [Subtype.dist_eq] using Int.pairwise_one_le_dist hne)) (hN n hn)
