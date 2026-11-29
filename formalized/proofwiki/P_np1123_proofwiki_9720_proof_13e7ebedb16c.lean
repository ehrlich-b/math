module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Reciprocal of Square of 1 minus Cosine of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_Square_of_1_minus_Cosine_of_a_x"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5jmpozwb.lean"], "exit": 0}, "proof_sha256": "13e7ebedb16c01c73a99b7d426c1a52c7335ab191f97410da3318c3c4037d3a1", "stored_at": "2026-11-24T15:01:13+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {\mathrm d x} {\left({1 - \cos a x}\right)^2} = \frac {-1} {2a} \cot \frac {a x} 2 - \frac 1 {6 a} \cot^3 \frac {a x} 2 + C$

Citation: {"source": "ProofWiki, \"Primitive of Reciprocal of Square of 1 minus Cosine of a x\"", "url": "https://proofwiki.org/wiki/Primitive_of_Reciprocal_of_Square_of_1_minus_Cosine_of_a_x", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9720_e582de4498 : ∀ (a x C : ℝ), a ≠ 0 → Real.sin (a * x / 2) ≠ 0 → HasDerivAt (fun y : ℝ => -1 / (2 * a) * Real.cot (a * y / 2) - 1 / (6 * a) * (Real.cot (a * y / 2)) ^ 3 + C) (1 / (1 - Real.cos (a * x)) ^ 2) x := by
  intro a x C ha hs
  have hlin : HasDerivAt (fun y : ℝ => a * y / 2) (a / 2) x := by
    simpa using ((hasDerivAt_id x).const_mul a).div_const (2 : ℝ)
  have hc : HasDerivAt (fun y : ℝ => Real.cot (a * y / 2))
      ((-1 / Real.sin (a * x / 2) ^ 2) * (a / 2)) x := by
    convert hlin.cos.div hlin.sin hs using 1
    · ext y
      exact Real.cot_eq_cos_div_sin _
    · field_simp [hs]
      nlinarith [Real.sin_sq_add_cos_sq (a * x / 2)]
  have hbase := ((hc.const_mul (-1 / (2 * a))).add
      ((hc.pow 3).const_mul (-1 / (6 * a)))).add_const C
  have htrig : 1 - Real.cos (a * x) = 2 * Real.sin (a * x / 2) ^ 2 := by
    have harg : a * x = 2 * (a * x / 2) := by ring
    rw [harg, Real.cos_two_mul]
    have hsinarg : Real.sin (2 * (a * x / 2) / 2) = Real.sin (a * x / 2) := by
      congr 1
      ring
    rw [hsinarg]
    nlinarith [Real.sin_sq_add_cos_sq (a * x / 2)]
  have hder :
      (-1 / (2 * a)) * ((-1 / Real.sin (a * x / 2) ^ 2) * (a / 2)) +
        (-1 / (6 * a)) *
          (3 * Real.cot (a * x / 2) ^ 2 *
            ((-1 / Real.sin (a * x / 2) ^ 2) * (a / 2))) =
        1 / (1 - Real.cos (a * x)) ^ 2 := by
    rw [htrig, Real.cot_eq_cos_div_sin]
    field_simp [ha, hs]
    nlinarith [Real.sin_sq_add_cos_sq (a * x / 2)]
  convert hbase using 1
  · funext y
    dsimp
    field_simp [ha]
    ring
  · rw [← hder]
    norm_num
