module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Irrationals are Everywhere Dense in Reals/Normed Vector Space\"", "url": "https://proofwiki.org/wiki/Irrationals_are_Everywhere_Dense_in_Reals/Normed_Vector_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-m6oed6oe.lean"], "exit": 0}, "proof_sha256": "9d6ccc6e5c227b457f23464c41af932660bec5d061190e233a749052b21d3cb0", "stored_at": "2026-11-24T15:01:02+00:00"}
-/

public section

/--
Let $\struct {\R, \size {\, \cdot \,}}$ be the [[Real Numbers with Absolute Value form Normed Vector Space|normed vector space of real numbers]].
Let $\R \setminus \Q$ be the [[Definition:Irrational Number|set of irrational numbers]].
Then $\R \setminus \Q$ are [[Definition:Everywhere Dense/Normed Vector Space|everywhere dense]] in $\struct {\R, \size {\, \cdot \,}}$

Citation: {"source": "ProofWiki, \"Irrationals are Everywhere Dense in Reals/Normed Vector Space\"", "url": "https://proofwiki.org/wiki/Irrationals_are_Everywhere_Dense_in_Reals/Normed_Vector_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_19480_16adb324f7 : Dense {x : ℝ | Irrational x} := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn
    (show x - Real.sqrt 2 - ε < x - Real.sqrt 2 + ε by linarith)
  refine ⟨(q : ℝ) + Real.sqrt 2, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · unfold Irrational
    rintro ⟨r, hr⟩
    exact irrational_sqrt_two ⟨r - q, by push_cast; linarith⟩
