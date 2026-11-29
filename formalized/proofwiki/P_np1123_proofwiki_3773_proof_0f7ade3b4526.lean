module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Fundamental Theorem of Calculus/First Part\"", "url": "https://proofwiki.org/wiki/Fundamental_Theorem_of_Calculus/First_Part"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-cpxdzqmb.lean"], "exit": 0}, "proof_sha256": "0f7ade3b45265fab48de77db06661b03386e0c4f527de257b3ab62ea99345a81", "stored_at": "2026-11-24T15:01:20+00:00"}
-/

public section

/--
Let $f$ be a [[Definition:Real Function|real function]] which is [[Definition:Continuous on Interval|continuous]] on the [[Definition:Closed Real Interval|closed interval]] $\closedint a b$.
Let $F$ be a [[Definition:Real Function|real function]] which is defined on $\closedint a b$ by:
:$\displaystyle \map F x = \int_a^x \map f t \rd t$
Then $F$ is a [[Definition:Primitive (Calculus)|primitive]] of $f$ on $\closedint a b$.

Citation: {"source": "ProofWiki, \"Fundamental Theorem of Calculus/First Part\"", "url": "https://proofwiki.org/wiki/Fundamental_Theorem_of_Calculus/First_Part", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3773_83d5b32c80 : ∀ (a b : ℝ) (f : ℝ → ℝ), ContinuousOn f (Set.Icc a b) → ∀ (F : ℝ → ℝ), (∀ x ∈ Set.Icc a b, F x = ∫ t in a..x, f t) → ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (f x) (Set.Icc a b) x := by
  intro a b f hf F hF x hx
  have hax : a ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  have hcont_ax : ContinuousOn f (Set.uIcc a x) :=
    hf.mono (by
      rw [Set.uIcc_of_le hax]
      intro y hy
      exact ⟨hy.1, le_trans hy.2 hxb⟩)
  have hint : IntervalIntegrable f MeasureTheory.volume a x := hcont_ax.intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter f (nhdsWithin x (Set.Icc a b)) :=
    hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
  have hderiv : HasDerivWithinAt (fun u => ∫ t in a..u, f t) (f x) (Set.Icc a b) x :=
    @intervalIntegral.integral_hasDerivWithinAt_right ℝ inferInstance inferInstance inferInstance f a x hint
      (Set.Icc a b) (Set.Icc a b) (@intervalIntegral.FTCFilter.nhdsIcc x a b ⟨hx⟩) hmeas (hf x hx)
  exact hderiv.congr (fun y hy => hF y hy) (hF x hx)
