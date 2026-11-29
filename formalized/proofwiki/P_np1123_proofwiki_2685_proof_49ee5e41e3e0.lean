module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cauchy's Integral Formula\"", "url": "https://proofwiki.org/wiki/Cauchy's_Integral_Formula"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-n3z6j_ua.lean"], "exit": 0}, "proof_sha256": "49ee5e41e3e0795e9163db271becb500ac4f204920e06cd83e32dcce47671e74", "stored_at": "2026-11-24T15:01:04+00:00"}
-/

public section

/--
Let $D = \set {z \in \C: \cmod z \le r}$ be the [[Definition:Closed Disk|closed disk]] of [[Definition:Radius of Closed Disk|radius]] $r$ in $\C$.
Let $f: U \to \C$ be [[Definition:Holomorphic Function|holomorphic]] on some [[Definition:Open Set (Complex Analysis)|open set]] containing $D$.
Then for each $a$ in the [[Definition:Interior (Complex Analysis)|interior]] of $D$:
:$\displaystyle \map f a = \frac 1 {2 \pi i} \int_{\partial D} \frac {\map f z} {\paren {z - a} } \rd z$
where $\partial D$ is the [[Definition:Boundary (Geometry)|boundary]] of $D$, and is traversed [[Definition:Anticlockwise|anticlockwise]].

Citation: {"source": "ProofWiki, \"Cauchy's Integral Formula\"", "url": "https://proofwiki.org/wiki/Cauchy's_Integral_Formula", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2685_5660a0c15a : ∀ (r : ℝ) (U : Set ℂ) (f : ℂ → ℂ), IsOpen U → Metric.closedBall (0 : ℂ) r ⊆ U → DifferentiableOn ℂ f U → ∀ a ∈ Metric.ball (0 : ℂ) r, f a = (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(0, r), f z / (z - a) := by
  intro r U f hU hball hf a ha
  have hc : ContinuousOn f (Metric.closedBall (0 : ℂ) r) :=
    hf.continuousOn.mono hball
  have hd : ∀ x ∈ Metric.ball (0 : ℂ) r \ (∅ : Set ℂ), DifferentiableAt ℂ f x :=
    fun _ hx => hf.differentiableAt (hU.mem_nhds (hball (Metric.ball_subset_closedBall hx.1)))
  have h := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty ha hc hd
  simpa [div_eq_mul_inv, mul_comm] using h.symm
