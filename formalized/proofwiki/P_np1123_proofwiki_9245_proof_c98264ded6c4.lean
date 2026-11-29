module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of Function of Arccosine\"", "url": "https://proofwiki.org/wiki/Primitive_of_Function_of_Arccosine"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-m2bmoua0.lean"], "exit": 0}, "proof_sha256": "c98264ded6c48fd29b14cc189da7b61b9b64959f3cf31d0ab7f40e756cee72f1", "stored_at": "2026-11-24T15:01:21+00:00"}
-/

public section

/--
:$\displaystyle \int F \paren {\arccos \frac x a} \rd x = -a \int F \paren u \sin u \rd u$
where $u = \arccos \dfrac x a$.

Citation: {"source": "ProofWiki, \"Primitive of Function of Arccosine\"", "url": "https://proofwiki.org/wiki/Primitive_of_Function_of_Arccosine", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9245_024273e3e1 : ∀ (a : ℝ) (F G : ℝ → ℝ) (x : ℝ),
    a ≠ 0 → -1 < x / a → x / a < 1 →
    HasDerivAt G
      (F (Real.arccos (x / a)) * Real.sin (Real.arccos (x / a)))
      (Real.arccos (x / a)) →
    HasDerivAt (fun x => -a * G (Real.arccos (x / a)))
      (F (Real.arccos (x / a))) x := by
  intro a F G x ha h₁ h₂ hG
  have hrad : 0 < 1 - (x / a) ^ 2 := by
    nlinarith
  have hradEq : 1 - x ^ 2 * (a ^ 2)⁻¹ = 1 - (x / a) ^ 2 := by
    field_simp [ha]
  have hroot' : √(1 - x ^ 2 * (a ^ 2)⁻¹) ≠ 0 := by
    rw [hradEq]
    exact (Real.sqrt_pos.2 hrad).ne'
  have hinner : HasDerivAt (fun z : ℝ => Real.arccos (z / a))
      (-(1 / √(1 - (x / a) ^ 2)) * (1 / a)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arccos (ne_of_gt h₁) (ne_of_lt h₂)).comp x
        ((hasDerivAt_id x).div_const a)
  have houter : HasDerivAt (fun z : ℝ => G (Real.arccos (z / a)))
      ((F (Real.arccos (x / a)) * Real.sin (Real.arccos (x / a))) *
        (-(1 / √(1 - (x / a) ^ 2)) * (1 / a))) x := by
    simpa [Function.comp_def] using hG.comp x hinner
  convert houter.const_mul (-a) using 1
  · rw [Real.sin_arccos]
    simp only [one_div]
    ring_nf
    simp [ha, hroot']
