module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Expectation of Function of Discrete Random Variable\"", "url": "https://proofwiki.org/wiki/Expectation_of_Function_of_Discrete_Random_Variable"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5l7ploc7.lean"], "exit": 0}, "proof_sha256": "d4e1bbee892a9c2b912ec5eac52a4ae59f573c04d9aaaebaf171fe733f017329", "stored_at": "2026-11-24T14:00:32+00:00"}
-/

public section

/--
Let $X$ be a [[Definition:Discrete Random Variable|discrete random variable]].
Let $\expect X$ be the [[Definition:Expectation|expectation]] of $X$.
Let $g: \R \to \R$ be a [[Definition:Real Function|real function]].
Then:
:$\displaystyle \expect {g \sqbrk X} = \sum_{x \mathop \in \Omega_X} \map g x \, \map \Pr {X = x}$
whenever the sum is [[Definition:Absolutely Convergent Series|absolutely convergent]].

Citation: {"source": "ProofWiki, \"Expectation of Function of Discrete Random Variable\"", "url": "https://proofwiki.org/wiki/Expectation_of_Function_of_Discrete_Random_Variable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2096_be4cafe4c5 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (X : Ω → ℝ) (g : ℝ → ℝ), Measurable X → Countable (Set.range X) → Summable (fun x : Set.range X => |g x.1 * (μ {ω : Ω | X ω = x.1}).toReal|) → (∫ ω, g (X ω) ∂μ) = ∑' x : Set.range X, g x.1 * (μ {ω : Ω | X ω = x.1}).toReal := by
  intro Ω m μ hμ X g hX hcount hsum
  let F : Set.range X → Ω → ℝ := fun x =>
    Set.indicator {ω | X ω = x.1} (fun _ => g x.1)
  have hset (x : Set.range X) : MeasurableSet {ω : Ω | X ω = x.1} :=
    (measurableSet_singleton x.1).preimage hX
  have hFint (x : Set.range X) : MeasureTheory.Integrable (F x) μ := by
    apply (MeasureTheory.integrable_const (g x.1)).indicator
    exact hset x
  have hnorm (x : Set.range X) :
      (∫ ω, ‖F x ω‖ ∂μ) = |g x.1 * (μ {ω : Ω | X ω = x.1}).toReal| := by
    calc
      (∫ ω, ‖F x ω‖ ∂μ) = ∫ ω, ({ω : Ω | X ω = x.1}.indicator (fun _ => |g x.1|)) ω ∂μ := by
        congr 1
        funext ω
        by_cases h : X ω = x.1 <;> simp [F, h]
      _ = μ.real {ω : Ω | X ω = x.1} * |g x.1| := by
        rw [MeasureTheory.integral_indicator_const, smul_eq_mul]
        exact hset x
      _ = |g x.1 * (μ {ω : Ω | X ω = x.1}).toReal| := by
        rw [MeasureTheory.measureReal_def, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        ring
  have hFsum : Summable (fun x : Set.range X => ∫ ω, ‖F x ω‖ ∂μ) := by
    simpa only [hnorm] using hsum
  have hpoint (ω : Ω) : (∑' x : Set.range X, F x ω) = g (X ω) := by
    let a : Set.range X := ⟨X ω, ⟨ω, rfl⟩⟩
    rw [tsum_eq_single a]
    · simp [F, a]
    · intro b hb
      have hval : b.1 ≠ X ω := by
        intro h
        apply hb
        exact Subtype.ext h
      simp [F, Ne.symm hval]
  have hterms (x : Set.range X) :
      (∫ ω, F x ω ∂μ) = g x.1 * (μ {ω : Ω | X ω = x.1}).toReal := by
    dsimp [F]
    rw [MeasureTheory.integral_indicator_const (g x.1) (hset x), smul_eq_mul,
      MeasureTheory.measureReal_def]
    ring
  calc
    (∫ ω, g (X ω) ∂μ) = ∫ ω, ∑' x : Set.range X, F x ω ∂μ := by
      congr 1
      funext ω
      exact (hpoint ω).symm
    _ = ∑' x : Set.range X, ∫ ω, F x ω ∂μ :=
      (@MeasureTheory.integral_tsum_of_summable_integral_norm
        Ω ℝ _ _ m μ (Set.range X) hcount F hFint hFsum).symm
    _ = ∑' x : Set.range X, g x.1 * (μ {ω : Ω | X ω = x.1}).toReal :=
      tsum_congr hterms
