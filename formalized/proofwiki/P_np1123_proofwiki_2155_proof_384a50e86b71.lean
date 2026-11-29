module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Maximum Modulus Principle\"", "url": "https://proofwiki.org/wiki/Maximum_Modulus_Principle"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-dapzcald.lean"], "exit": 0}, "proof_sha256": "384a50e86b71347764e990510fa211694a2efa8ef9eae30fb20d41434022548b", "stored_at": "2026-11-24T16:00:53+00:00"}
-/

public section

/--
A non-constant [[Definition:Analytic Function|analytic function]] $f$ in an [[Definition:Open Set (Complex Analysis)|open]] [[Definition:Connected Set (Topology)|connected set]] $D$ does not have any interior maximum points.
That is, for each $z \in D$ and $\delta > 0$, there exists some $\omega \in B_\delta \left({z}\right) \cap D$, such that:
:$\left\vert{f \left({\omega}\right)}\right\vert > \left\vert{f \left({z}\right)}\right\vert$.

Citation: {"source": "ProofWiki, \"Maximum Modulus Principle\"", "url": "https://proofwiki.org/wiki/Maximum_Modulus_Principle", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2155_e0e6b29300 : ∀ (f : ℂ → ℂ) (D : Set ℂ), IsOpen D → IsConnected D → AnalyticOn ℂ f D → (¬ ∃ c : ℂ, ∀ z ∈ D, f z = c) → ∀ z ∈ D, ∀ δ : ℝ, 0 < δ → ∃ ω ∈ Metric.ball z δ ∩ D, ‖f ω‖ > ‖f z‖ := by
  intro f D hDopen hDconn hf hnonconst z hz δ hδ
  classical
  by_contra h
  push Not at h
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hDopen z hz
  let r := min δ ε
  have hr : 0 < r := lt_min hδ hε
  have hballD : Metric.ball z r ⊆ D :=
    (Metric.ball_subset_ball (min_le_right δ ε)).trans hεsub
  have hmax : IsMaxOn (norm ∘ f) (Metric.ball z r) z := by
    intro w hw
    exact h w ⟨Metric.ball_subset_ball (min_le_left δ ε) hw, hballD hw⟩
  have hdiff : DifferentiableOn ℂ f (Metric.ball z r) :=
    hf.differentiableOn.mono hballD
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball z r).isPreconnected Metric.isOpen_ball hdiff (Metric.mem_ball_self hr) hmax
  have han : AnalyticOnNhd ℂ f D := by
    intro x hx
    rw [← analyticWithinAt_univ]
    exact (hf x hx).mono_of_mem_nhdsWithin (by simpa using hDopen.mem_nhds hx)
  have hlocal : Filter.EventuallyEq (nhds z) f (fun _ : ℂ => f z) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    exact heq hw
  have hconst := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq han
    analyticOnNhd_const hDconn.isPreconnected hz hlocal
  exact hnonconst ⟨f z, fun w hw => hconst hw⟩
