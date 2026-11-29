module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of x by Root of x squared plus a squared cubed\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_by_Root_of_x_squared_plus_a_squared_cubed"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-phdplm6w.lean"], "exit": 0}, "proof_sha256": "58af892592a6168342b4c89e2573cfa61ea6ba614258bd4d3450001622586b44", "stored_at": "2026-11-24T16:01:07+00:00"}
-/

public section

/--
:$\displaystyle \int x \left({\sqrt {x^2 + a^2} }\right)^3 \ \mathrm d x = \frac {\left({\sqrt {x^2 + a^2} }\right)^5} 5 + C$

Citation: {"source": "ProofWiki, \"Primitive of x by Root of x squared plus a squared cubed\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_by_Root_of_x_squared_plus_a_squared_cubed", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9447_4a9e2f70f2 : ∀ (a C x : ℝ), HasDerivAt (fun x : ℝ => (Real.sqrt (x ^ 2 + a ^ 2)) ^ 5 / 5 + C) (x * (Real.sqrt (x ^ 2 + a ^ 2)) ^ 3) x := by
  intro a C x
  by_cases h : x ^ 2 + a ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg a]
    have ha : a = 0 := by nlinarith [sq_nonneg x]
    subst x
    subst a
    apply (hasDerivAt_iff_tendsto_slope_zero).2
    have hcont : ContinuousAt (fun t : ℝ => t ^ 3 * Real.sqrt (t ^ 2) / 5) 0 := by
      fun_prop
    have htend : Filter.Tendsto (fun t : ℝ => t ^ 3 * Real.sqrt (t ^ 2) / 5) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have heq : (fun t : ℝ => t ^ 3 * Real.sqrt (t ^ 2) / 5) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t => t⁻¹ • (Real.sqrt ((0 + t) ^ 2 + 0 ^ 2) ^ 5 / 5 + C -
          (Real.sqrt (0 ^ 2 + 0 ^ 2) ^ 5 / 5 + C))) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := by simpa using ht
      have hpow : (Real.sqrt (t ^ 2)) ^ 5 = t ^ 4 * Real.sqrt (t ^ 2) := by
        calc
          (Real.sqrt (t ^ 2)) ^ 5 = (Real.sqrt (t ^ 2)) ^ 2 * (Real.sqrt (t ^ 2)) ^ 2 * Real.sqrt (t ^ 2) := by ring
          _ = t ^ 4 * Real.sqrt (t ^ 2) := by rw [Real.sq_sqrt (sq_nonneg t)]; ring
      have hh : t⁻¹ * ((Real.sqrt (t ^ 2)) ^ 5 / 5 + C -
          ((Real.sqrt (0 ^ 2)) ^ 5 / 5 + C)) = t ^ 3 * Real.sqrt (t ^ 2) / 5 := by
        rw [show Real.sqrt (0 ^ 2) = 0 by simp, hpow]
        field_simp [ht0]
        ring
      simpa [smul_eq_mul] using hh.symm
    simpa [Real.sqrt_zero] using htend.congr' heq
  · have hpos : 0 < x ^ 2 + a ^ 2 := by
      have hnonneg : 0 ≤ x ^ 2 + a ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg a)
      exact lt_of_le_of_ne hnonneg (Ne.symm h)
    have hq : HasDerivAt (fun y : ℝ => y ^ 2 + a ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).add_const (a ^ 2)
    have hs : HasDerivAt (fun y : ℝ => Real.sqrt (y ^ 2 + a ^ 2))
        ((2 * x) / (2 * Real.sqrt (x ^ 2 + a ^ 2))) x := hq.sqrt h
    have hfinal := (hs.pow 5).div_const 5 |>.add_const C
    have hr : Real.sqrt (x ^ 2 + a ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
    convert hfinal using 1
    norm_num
    field_simp [hr]
