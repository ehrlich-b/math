module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Monotone Convergence Theorem (Measure Theory)\"", "url": "https://proofwiki.org/wiki/Monotone_Convergence_Theorem_(Measure_Theory)"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-r7tw743h.lean"], "exit": 0}, "proof_sha256": "9151defc91b59bfd434e69e4825765f78154af6f2b2ea6e578b3e79d53371ed6", "stored_at": "2026-11-24T15:01:21+00:00"}
-/

public section

/--
Let $\struct {X, \Sigma, \mu}$ be a [[Definition:Measure Space|measure space]].
Let $\sequence {u_n}_{n \mathop \in \N} \in \map {\LL^1} \mu$, $u_n: X \to \R$ be a [[Definition:Increasing Sequence of Real-Valued Functions|increasing sequence]] of [[Definition:Integrable Function on Measure Space|$\mu$-integrable functions]].
Let $\displaystyle \sup_{n \mathop \in \N} u_n: X \to \overline \R$ be the [[Definition:Pointwise Supremum of Real-Valued Functions|pointwise supremum]] of the $u_n$.
Then $\displaystyle \sup_{n \mathop \in \N} u_n$ is [[Definition:Integrable Function on Measure Space|$\mu$-integrable]] {{iff}}:
:$\displaystyle \sup_{n \mathop \in \N} \int u_n \rd \mu < +\infty$
and, in that case:
:$\displaystyle \int \sup_{n \mathop \in \N} u_n \rd \mu = \sup_{n \mathop \in \N} \int u_n \rd \mu$

Citation: {"source": "ProofWiki, \"Monotone Convergence Theorem (Measure Theory)\"", "url": "https://proofwiki.org/wiki/Monotone_Convergence_Theorem_(Measure_Theory)", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5158_a8c91af0b9 : ∀ {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (u : ℕ → α → ℝ), (∀ n, MeasureTheory.Integrable (u n) μ) → (∀ n x, u n x ≤ u (n + 1) x) → ((∃ g : α → ℝ, MeasureTheory.Integrable g μ ∧ (∀ᵐ x ∂μ, Filter.Tendsto (fun n : ℕ => u n x) Filter.atTop (nhds (g x)))) ↔ BddAbove (Set.range (fun n : ℕ => ∫ x, u n x ∂μ))) ∧ (∀ g : α → ℝ, (MeasureTheory.Integrable g μ ∧ (∀ᵐ x ∂μ, Filter.Tendsto (fun n : ℕ => u n x) Filter.atTop (nhds (g x)))) → ∫ x, g x ∂μ = sSup (Set.range (fun n : ℕ => ∫ x, u n x ∂μ))) := by
  intro α hα μ u hu hmono
  have hmonoSeq : ∀ᵐ x ∂μ, Monotone (fun n => u n x) :=
    Filter.Eventually.of_forall fun x => monotone_nat_of_le_succ (fun n => hmono n x)
  constructor
  · constructor
    · rintro ⟨g, hg, hconv⟩
      refine ⟨∫ x, g x ∂μ, ?_⟩
      rintro y ⟨n, rfl⟩
      have hle : ∀ᵐ x ∂μ, u n x ≤ g x := by
        filter_upwards [hconv, hmonoSeq] with x hx hm
        exact ge_of_tendsto hx (Filter.eventually_atTop.2 ⟨n, fun m hnm => hm hnm⟩)
      exact MeasureTheory.integral_mono_ae (hu n) hg hle
    · intro hb
      rcases hb with ⟨C, hC⟩
      have hinc : ∀ n x, u 0 x ≤ u n x := by
        intro n x
        exact (monotone_nat_of_le_succ (fun k => hmono k x)) (Nat.zero_le n)
      let f : ℕ → α → ENNReal := fun n x => ENNReal.ofReal (u n x - u 0 x)
      let F : α → ENNReal := fun x => ⨆ n, f n x
      have hfmeas : ∀ n, AEMeasurable (f n) μ := by
        intro n
        exact ((hu n).sub (hu 0)).aemeasurable.ennreal_ofReal
      have hfmono : ∀ n m x, n ≤ m → f n x ≤ f m x := by
        intro n m x hnm
        apply ENNReal.ofReal_le_ofReal
        exact sub_le_sub_right ((monotone_nat_of_le_succ (fun k => hmono k x)) hnm) _
      have hFmeas : AEMeasurable F μ := by
        dsimp [F]
        exact AEMeasurable.iSup hfmeas
      have hnonneg : ∀ n, 0 ≤ᵐ[μ] fun x => u n x - u 0 x := by
        intro n
        exact Filter.Eventually.of_forall fun x => sub_nonneg.mpr (hinc n x)
      have hlin : ∀ n, ∫⁻ x, f n x ∂μ = ENNReal.ofReal (∫ x, u n x ∂μ - ∫ x, u 0 x ∂μ) := by
        intro n
        have ht := MeasureTheory.ofReal_integral_eq_lintegral_ofReal ((hu n).sub (hu 0)) (hnonneg n)
        simpa only [f, Pi.sub_apply, MeasureTheory.integral_sub (hu n) (hu 0)] using ht.symm
      have hFle : ∫⁻ x, F x ∂μ ≤ ENNReal.ofReal (C - ∫ x, u 0 x ∂μ) := by
        calc
          ∫⁻ x, F x ∂μ = ⨆ n, ∫⁻ x, f n x ∂μ := by
            simpa [F] using MeasureTheory.lintegral_iSup' hfmeas (Filter.Eventually.of_forall fun x n m hnm => hfmono n m x hnm)
          _ ≤ ENNReal.ofReal (C - ∫ x, u 0 x ∂μ) := iSup_le fun n => by
            rw [hlin n]
            apply ENNReal.ofReal_le_ofReal
            exact sub_le_sub_right (hC ⟨n, rfl⟩) _
      have hFne : ∫⁻ x, F x ∂μ ≠ ⊤ := by
        apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        exact hFle
      have hFtoReal : MeasureTheory.Integrable (fun x => (F x).toReal) μ :=
        MeasureTheory.integrable_toReal_of_lintegral_ne_top hFmeas hFne
      have hFfinite : ∀ᵐ x ∂μ, F x < ⊤ := MeasureTheory.ae_lt_top' hFmeas hFne
      have hconv : ∀ᵐ x ∂μ, Filter.Tendsto (fun n : ℕ => u n x) Filter.atTop (nhds ((F x).toReal + u 0 x)) := by
        filter_upwards [hFfinite] with x hx
        have hlim : Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (F x)) :=
          tendsto_atTop_iSup (fun n m hnm => hfmono n m x hnm)
        have hlim' : Filter.Tendsto (fun n => (f n x).toReal) Filter.atTop (nhds ((F x).toReal)) :=
          (ENNReal.continuousAt_toReal hx.ne).tendsto.comp hlim
        have heq : (fun n => u n x) = fun n => (f n x).toReal + u 0 x := by
          funext n
          dsimp [f]
          rw [ENNReal.toReal_ofReal]
          · ring
          · exact sub_nonneg.mpr (hinc n x)
        rw [heq]
        exact hlim'.add tendsto_const_nhds
      refine ⟨fun x => (F x).toReal + u 0 x, hFtoReal.add (hu 0), hconv⟩
  · intro g hg
    have hle : ∀ᵐ x ∂μ, ∀ n, u n x ≤ g x := by
      filter_upwards [hg.2, hmonoSeq] with x hx hm n
      exact ge_of_tendsto hx (Filter.eventually_atTop.2 ⟨n, fun m hnm => hm hnm⟩)
    have hInt : Filter.Tendsto (fun n => ∫ x, u n x ∂μ) Filter.atTop (nhds (∫ x, g x ∂μ)) :=
      MeasureTheory.integral_tendsto_of_tendsto_of_monotone hu hg.1 hmonoSeq hg.2
    have hBdd : BddAbove (Set.range (fun n : ℕ => ∫ x, u n x ∂μ)) :=
      ⟨∫ x, g x ∂μ, fun y hy => by
        rcases hy with ⟨n, rfl⟩
        exact MeasureTheory.integral_mono_ae (hu n) hg.1 (hle.mono fun x hx => hx n)⟩
    apply le_antisymm
    · apply le_of_tendsto hInt
      exact Filter.Eventually.of_forall fun n => le_csSup hBdd ⟨n, rfl⟩
    · apply csSup_le (Set.range_nonempty _)
      rintro y ⟨n, rfl⟩
      exact MeasureTheory.integral_mono_ae (hu n) hg.1 (hle.mono fun x hx => hx n)
