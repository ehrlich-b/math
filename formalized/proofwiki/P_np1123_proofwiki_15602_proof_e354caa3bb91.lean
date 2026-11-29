module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Variance of Continuous Uniform Distribution\"", "url": "https://proofwiki.org/wiki/Variance_of_Continuous_Uniform_Distribution"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-tyiowi9z.lean"], "exit": 0}, "proof_sha256": "e354caa3bb9132ef213f1e998ab58d0d135a43cb7c1d3dafe42783d64020c2ba", "stored_at": "2026-11-24T17:00:44+00:00"}
-/

public section

/--
Let $X \sim \ContinuousUniform a b$ for some $a, b \in \R$, $a \ne b$, where $\operatorname U$ is the [[Definition:Continuous Uniform Distribution|continuous uniform distribution]].
Then:
:$\var X = \dfrac {\paren {b - a}^2} {12}$

Citation: {"source": "ProofWiki, \"Variance of Continuous Uniform Distribution\"", "url": "https://proofwiki.org/wiki/Variance_of_Continuous_Uniform_Distribution", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15602_3d8ef32058 : ∀ (X : MeasureTheory.Measure ℝ) (a b : ℝ), a ≠ b →
    X = (ENNReal.ofReal ((max a b - min a b)⁻¹)) • (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (min a b) (max a b))) →
    (∫ x : ℝ, (x - ∫ y : ℝ, y ∂X) ^ 2 ∂X) = (b - a) ^ 2 / 12 := by
  intro X a b hab hX
  let l := min a b
  let u := max a b
  have hlu : l ≤ u := min_le_max
  have hlen : l < u := by
    rcases le_total a b with hab' | hba'
    · have hlt : a < b := lt_of_le_of_ne hab' hab
      simpa [l, u, min_eq_left hab', max_eq_right hab'] using hlt
    · have hlt : b < a := lt_of_le_of_ne hba' hab.symm
      simpa [l, u, min_eq_right hba', max_eq_left hba'] using hlt
  let k := ENNReal.ofReal ((u - l)⁻¹)
  have hk : k.toReal = (u - l)⁻¹ := by
    simp [k, le_of_lt hlen]
  have hX' : X = k • MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc l u) := by
    simpa [k, l, u] using hX
  have hmeanSet : (∫ x : ℝ, x ∂MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc l u)) =
      ∫ x in Set.Icc l u, x ∂MeasureTheory.volume := rfl
  have hvarSet : (∫ x : ℝ, (x - (l + u) / 2) ^ 2 ∂MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc l u)) =
      ∫ x in Set.Icc l u, (x - (l + u) / 2) ^ 2 ∂MeasureTheory.volume := rfl
  have hIntx : (∫ x in Set.Icc l u, x ∂MeasureTheory.volume) = (u ^ 2 - l ^ 2) / 2 := by
    have hderiv : ∀ t ∈ Set.uIcc l u, HasDerivAt (fun z : ℝ => z ^ 2 / 2) t t := by
      intro t ht
      convert (((hasDerivAt_id t).pow 2).div_const 2) using 1
      · ext z
        rfl
      · norm_num
    have hint : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume l u :=
      continuous_id.intervalIntegrable (μ := MeasureTheory.volume) l u
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hcenter : ∫ y : ℝ, y ∂X = (l + u) / 2 := by
    rw [hX', MeasureTheory.integral_smul_measure, smul_eq_mul, hmeanSet, hIntx, hk]
    field_simp [ne_of_gt hlen]
    ring
  have hvarInt : (∫ x in Set.Icc l u, (x - (l + u) / 2) ^ 2 ∂MeasureTheory.volume) =
      (u - l) ^ 3 / 12 := by
    have hderiv : ∀ t ∈ Set.uIcc l u,
        HasDerivAt (fun z : ℝ => (z - (l + u) / 2) ^ 3 / 3)
          ((t - (l + u) / 2) ^ 2) t := by
      intro t ht
      convert ((((hasDerivAt_id t).sub_const ((l + u) / 2)).pow 3).div_const 3) using 1
      · ext z
        dsimp
      · simp only [id_eq]
        norm_num
    have hint : IntervalIntegrable (fun t : ℝ => (t - (l + u) / 2) ^ 2) MeasureTheory.volume l u :=
      (by fun_prop : Continuous (fun t : ℝ => (t - (l + u) / 2) ^ 2)).intervalIntegrable
        (μ := MeasureTheory.volume) l u
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlu]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hsq : (u - l) ^ 2 = (b - a) ^ 2 := by
    rcases le_total a b with hab' | hba'
    · simp [l, u, min_eq_left hab', max_eq_right hab']
    · simp [l, u, min_eq_right hba', max_eq_left hba']
      ring
  rw [hcenter, hX', MeasureTheory.integral_smul_measure, smul_eq_mul, hvarSet, hvarInt, hk]
  have hcancel : (u - l)⁻¹ * ((u - l) ^ 3 / 12) = (u - l) ^ 2 / 12 := by
    field_simp [ne_of_gt hlen]
  rw [hcancel, hsq]
