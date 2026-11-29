module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sum of Squares of Standard Gaussian Random Variables has Chi-Squared Distribution\"", "url": "https://proofwiki.org/wiki/Sum_of_Squares_of_Standard_Gaussian_Random_Variables_has_Chi-Squared_Distribution"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8vuktjpm.lean"], "exit": 0}, "proof_sha256": "4b0a4e43a19b27ca06b5aad51e5991d27b7519d3f644e2f701d957d260a02b43", "stored_at": "2026-11-24T17:00:46+00:00"}
-/

public section

/--
Let $X_1, X_2, \ldots, X_n$ be [[Definition:Independent Random Variables|independent random variables]].
Let $X_i \sim \Gaussian 0 1$ for $1 \le i \le n$ where $\Gaussian 0 1$ is the [[Definition:Standard Gaussian Distribution|standard Gaussian Distribution]].
Then:
:$\displaystyle \sum_{i \mathop = 1}^n X^2_i \sim \chi^2_n$
where $\chi^2_n$ is the [[Definition:Chi-Squared Distribution|chi-squared distribution]] with $n$ degrees of freedom.

Citation: {"source": "ProofWiki, \"Sum of Squares of Standard Gaussian Random Variables has Chi-Squared Distribution\"", "url": "https://proofwiki.org/wiki/Sum_of_Squares_of_Standard_Gaussian_Random_Variables_has_Chi-Squared_Distribution", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17628_0be0c58ef9 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (n : ℕ)
    (X : Fin n → Ω → ℝ),
    (∀ i, Measurable (X i)) →
    ProbabilityTheory.iIndepFun X μ →
    (∀ i, MeasureTheory.Measure.map (X i) μ = ProbabilityTheory.gaussianReal 0 1) →
    MeasureTheory.Measure.map (fun ω => ∑ i : Fin n, (X i ω) ^ 2) μ =
      MeasureTheory.Measure.map (fun x : Fin n → ℝ => ∑ i : Fin n, (x i) ^ 2)
        (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
  intro Ω _ μ _ n X hX hInd hLaw
  let Y : Ω → Fin n → ℝ := fun ω i => X i ω
  let S : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, (x i) ^ 2
  have hY : Measurable Y := measurable_pi_iff.mpr (fun i => hX i)
  have hS : Measurable S := by
    dsimp [S]
    fun_prop
  have hjoint : μ.map Y = MeasureTheory.Measure.pi
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
    simpa [Y, hLaw] using
      hInd.map_fun_eq_pi_map (fun i => (hX i).aemeasurable)
  calc
    μ.map (fun ω => ∑ i : Fin n, (X i ω) ^ 2) = μ.map (S ∘ Y) := by
      rfl
    _ = (μ.map Y).map S := (MeasureTheory.Measure.map_map hS hY).symm
    _ = (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1).map S := by
      rw [hjoint]
    _ = MeasureTheory.Measure.map S
        (MeasureTheory.Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := rfl
