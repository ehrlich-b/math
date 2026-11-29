module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Covariance of Independent Random Variables is Zero\"", "url": "https://proofwiki.org/wiki/Covariance_of_Independent_Random_Variables_is_Zero"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5pzkl78r.lean"], "exit": 0}, "proof_sha256": "db507f7045f209efa47ba6b12e5800cf0164ad0118d7d69ec439966edf8f003a", "stored_at": "2026-11-24T17:00:46+00:00"}
-/

public section

/--
Let $X$ and $Y$ be [[Definition:Independent Random Variables|independent random variables]].
Let the [[Definition:Expectation|expectations]] of $X$ and $Y$ exist and be finite.
Then the [[Definition:Covariance|covariance]] of $X$ and $Y$ is $0$.

Citation: {"source": "ProofWiki, \"Covariance of Independent Random Variables is Zero\"", "url": "https://proofwiki.org/wiki/Covariance_of_Independent_Random_Variables_is_Zero", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17647_211dd6302b : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (X Y : Ω → ℝ), Measurable X → Measurable Y →
    ProbabilityTheory.IndepFun X Y μ → MeasureTheory.Integrable X μ → MeasureTheory.Integrable Y μ →
    ∫ ω, (X ω - ∫ ω, X ω ∂μ) * (Y ω - ∫ ω, Y ω ∂μ) ∂μ = 0 := by
  intro Ω _ μ _ X Y hXm hYm hXY hX hY
  let a : ℝ := ∫ ω, X ω ∂μ
  let b : ℝ := ∫ ω, Y ω ∂μ
  have hXc : ∫ ω, (X ω - a) ∂μ = 0 := by
    simp [a, MeasureTheory.integral_sub hX (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const]
  have hYc : ∫ ω, (Y ω - b) ∂μ = 0 := by
    simp [b, MeasureTheory.integral_sub hY (MeasureTheory.integrable_const _),
      MeasureTheory.integral_const]
  have hfa : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => x - a) (μ.map X) := by fun_prop
  have hfb : MeasureTheory.AEStronglyMeasurable (fun y : ℝ => y - b) (μ.map Y) := by fun_prop
  have hmul := hXY.integral_comp_mul_comp (f := fun x : ℝ => x - a)
    (g := fun y : ℝ => y - b) hXm.aemeasurable hYm.aemeasurable hfa hfb
  calc
    _ = (∫ ω, (X ω - a) ∂μ) * (∫ ω, (Y ω - b) ∂μ) := by
      simpa [a, b] using hmul
    _ = 0 := by rw [hXc, hYc]; simp
