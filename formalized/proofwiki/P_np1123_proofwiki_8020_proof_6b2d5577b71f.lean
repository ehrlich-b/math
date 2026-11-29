module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Secant of 210 Degrees\"", "url": "https://proofwiki.org/wiki/Secant_of_210_Degrees"}
Model: gpt-6-luna
Run ID: chunk-1124-055918-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9vc2yya6.lean"], "exit": 0}, "proof_sha256": "6b2d5577b71fa74a4c4d92deb4a7de6394c03bc21dabb1672139e8e61aa073fd", "stored_at": "2026-11-24T12:00:38+00:00"}
-/

public section

/--
:$\sec 210 \degrees = \sec \dfrac {7 \pi} 6 = -2 \dfrac {\sqrt 3} 3$

Citation: {"source": "ProofWiki, \"Secant of 210 Degrees\"", "url": "https://proofwiki.org/wiki/Secant_of_210_Degrees", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8020_f1e64acff7 : 1 / Real.cos (210 * Real.pi / 180) =
    1 / Real.cos (7 * Real.pi / 6) ∧
    1 / Real.cos (7 * Real.pi / 6) = -2 * Real.sqrt 3 / 3 := by
  constructor
  · have hangle : (210 : ℝ) * Real.pi / 180 = 7 * Real.pi / 6 := by ring
    rw [hangle]
  · have harg : (7 : ℝ) * Real.pi / 6 = Real.pi / 6 + Real.pi := by ring
    have hcos : Real.cos (7 * Real.pi / 6) = -Real.sqrt 3 / 2 := by
      rw [harg, Real.cos_add_pi, Real.cos_pi_div_six]
      ring
    rw [hcos]
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hs]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
