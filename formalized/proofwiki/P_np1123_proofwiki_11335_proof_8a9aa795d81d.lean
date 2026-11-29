module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Supremum of Absolute Value of Difference equals Difference between Supremum and Infimum\"", "url": "https://proofwiki.org/wiki/Supremum_of_Absolute_Value_of_Difference_equals_Difference_between_Supremum_and_Infimum"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zqq637iz.lean"], "exit": 0}, "proof_sha256": "8a9aa795d81ddbcbb356f6aa53b576232fc595cee87d106b159973a15014d6dd", "stored_at": "2026-11-24T12:00:42+00:00"}
-/

public section

/--
Let $f$ be a [[Definition:Real Function|real function]].
Let $S$ be a [[Definition:Subset|subset]] of the [[Definition:Domain (Set Theory)/Mapping|domain]] of $f$.
Let $\displaystyle \sup_{x \mathop \in S} \set {\map f x}$ and $\displaystyle \inf_{x \mathop \in S} \set {\map f x}$ exist.
Then $\displaystyle \sup_{x, y \mathop \in S} \set {\size {\map f x - \map f y} }$ exists and:
:$\displaystyle \sup_{x, y \mathop \in S} \set {\size {\map f x - \map f y} } = \sup_{x \mathop \in S} \set {\map f x} - \inf_{x \mathop \in S} \set {\map f x}$

Citation: {"source": "ProofWiki, \"Supremum of Absolute Value of Difference equals Difference between Supremum and Infimum\"", "url": "https://proofwiki.org/wiki/Supremum_of_Absolute_Value_of_Difference_equals_Difference_between_Supremum_and_Infimum", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11335_8af567b0f5 : ∀ (f : ℝ → ℝ) (S : Set ℝ) (a b : ℝ), IsLUB (f '' S) a → IsGLB (f '' S) b → IsLUB {z : ℝ | ∃ x ∈ S, ∃ y ∈ S, z = |f x - f y|} (a - b) := by
  intro f S a b ha hb
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases hz with ⟨x, hx, y, hy, rfl⟩
    have hfx : f x ∈ f '' S := ⟨x, hx, rfl⟩
    have hfy : f y ∈ f '' S := ⟨y, hy, rfl⟩
    rw [abs_le]
    constructor <;> nlinarith [ha.1 hfx, ha.1 hfy, hb.1 hfx, hb.1 hfy]
  · intro c hc
    have hfx : ∀ x ∈ S, f x ≤ c + b := by
      intro x hx
      by_contra hnot
      have hlt : c + b < f x := lt_of_not_ge hnot
      have hlt' : b < f x - c := by linarith
      obtain ⟨d, ⟨y, hy, rfl⟩, hdl⟩ := (isGLB_lt_iff hb).1 hlt'
      have hcabs : |f x - f y| ≤ c := hc ⟨x, hx, y, hy, rfl⟩
      linarith [le_abs_self (f x - f y)]
    have hupper : c + b ∈ upperBounds (f '' S) := by
      intro d hd
      rcases hd with ⟨x, hx, rfl⟩
      exact hfx x hx
    have ha_le : a ≤ c + b := (isLUB_le_iff ha).2 hupper
    linarith
