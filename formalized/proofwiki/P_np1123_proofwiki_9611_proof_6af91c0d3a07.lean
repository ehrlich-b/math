module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Primitive of x over x fourth plus a fourth\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_over_x_fourth_plus_a_fourth"}
Model: gpt-6-luna
Run ID: chunk-1124-084435-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-_zx03_rh.lean"], "exit": 0}, "proof_sha256": "6af91c0d3a07d738268563d4f5e885289a4ef842c349e81b613d6ed7c1045232", "stored_at": "2026-11-24T15:00:52+00:00"}
-/

public section

/--
:$\displaystyle \int \frac {x \rd x} {x^4 + a^4} = \frac 1 {2 a^2} \arctan \frac {x^2} {a^2}$

Citation: {"source": "ProofWiki, \"Primitive of x over x fourth plus a fourth\"", "url": "https://proofwiki.org/wiki/Primitive_of_x_over_x_fourth_plus_a_fourth", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_9611_1dc5069d28 : ∀ (a x : ℝ), a ≠ 0 → HasDerivAt (fun x : ℝ => (1 / (2 * a^2)) * Real.arctan (x^2 / a^2)) (x / (x^4 + a^4)) x := by
  intro a x ha
  have hsquare : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have hf : (id ^ (2 : ℕ) : ℝ → ℝ) = (fun y : ℝ => y ^ 2) := by
      funext y
      rfl
    simpa [hf] using (hasDerivAt_id x).pow 2
  have hinner : HasDerivAt (fun y : ℝ => y ^ 2 / a ^ 2) (2 * x / a ^ 2) x := by
    simpa using hsquare.div_const (a ^ 2)
  have h := (Real.hasDerivAt_arctan (x ^ 2 / a ^ 2)).comp x hinner
  have hout : HasDerivAt
      (fun y : ℝ => (1 / (2 * a ^ 2)) * Real.arctan (y ^ 2 / a ^ 2))
      ((1 / (2 * a ^ 2)) * ((1 / (1 + (x ^ 2 / a ^ 2) ^ 2)) * (2 * x / a ^ 2))) x := by
    exact h.const_mul (1 / (2 * a ^ 2))
  convert hout using 1
  field_simp [ha]
  ring
