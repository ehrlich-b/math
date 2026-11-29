module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Line Joining Centers of Two Circles Touching Internally\"", "url": "https://proofwiki.org/wiki/Line_Joining_Centers_of_Two_Circles_Touching_Internally"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-bg84v558.lean"], "exit": 0}, "proof_sha256": "6045ca31394eda2cbfd4e7ba88ebb219aa0d70adee4e558d72dfda7788ab4b42", "stored_at": "2026-11-24T14:00:25+00:00"}
-/

public section

/--
Let two [[Definition:Circle|circles]] touch internally.
Then the [[Definition:Straight Line|straight line]] joining their [[Definition:Center of Circle|centers]] passes through the [[Definition:Point|point]] where they touch.
{{:Euclid:Proposition/III/11}}

Citation: {"source": "ProofWiki, \"Line Joining Centers of Two Circles Touching Internally\"", "url": "https://proofwiki.org/wiki/Line_Joining_Centers_of_Two_Circles_Touching_Internally", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2158_e419bc4161 : ∀ (c₁ c₂ p : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ),
  0 < r₂ →
  r₂ < r₁ →
  dist c₁ c₂ = r₁ - r₂ →
  dist c₁ p = r₁ →
  dist c₂ p = r₂ →
  ∃ t : ℝ, p = c₁ + t • (c₂ - c₁) := by
  intro c₁ c₂ p r₁ r₂ hr₂ hr₁ hdist h₁ h₂
  let x : EuclideanSpace ℝ (Fin 2) := c₂ - c₁
  let y : EuclideanSpace ℝ (Fin 2) := p - c₂
  have hx : ‖x‖ = r₁ - r₂ := by
    simpa [x, dist_eq_norm, norm_sub_rev] using hdist
  have hy : ‖y‖ = r₂ := by
    simpa [y, dist_eq_norm, norm_sub_rev] using h₂
  have hxy : ‖x + y‖ = r₁ := by
    have hsum : x + y = p - c₁ := by
      dsimp [x, y]
      abel
    rw [hsum]
    simpa [dist_eq_norm, norm_sub_rev] using h₁
  have htri : ‖x + y‖ = ‖x‖ + ‖y‖ := by
    rw [hxy, hx, hy]
    linarith
  have hcol : r₂ • x = (r₁ - r₂) • y := by
    simpa [hx, hy] using (norm_add_eq_iff_real.mp htri)
  have hd : r₁ - r₂ ≠ 0 := ne_of_gt (sub_pos.mpr hr₁)
  have hyx : y = (r₂ / (r₁ - r₂)) • x := by
    calc
      y = (r₁ - r₂)⁻¹ • ((r₁ - r₂) • y) := by
        rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
      _ = (r₁ - r₂)⁻¹ • (r₂ • x) := by rw [← hcol]
      _ = (r₂ / (r₁ - r₂)) • x := by
        rw [smul_smul]
        congr 1
        ring
  refine ⟨1 + r₂ / (r₁ - r₂), ?_⟩
  have hrep : p = c₁ + (x + y) := by
    dsimp [x, y]
    abel
  rw [hrep, hyx]
  simp [add_smul, x]
