module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Partial Derivatives of x tan^-1 (x^2 + y)\"", "url": "https://proofwiki.org/wiki/Partial_Derivatives_of_x_tan^-1_(x^2_+_y)"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7f8ghvsx.lean"], "exit": 0}, "proof_sha256": "a5de715efa45bfe99a4a5f568298eecc32ff14319d9ac55c4d9e94c53eeceddd", "stored_at": "2026-11-24T14:00:32+00:00"}
-/

public section

/--
Let:
:$\map f {x, y} = x \map \arctan {x^2 + y}$
Then:
{{begin-eqn}}
{{eqn | l = \map {f_1} {1, 0}
      | r = \dfrac \pi 4 + 1
}}
{{eqn | l = \map {f_2} {x, y}
      | r = \dfrac x {1 + \paren {x^2 + y}^2}
}}
{{end-eqn}}

Citation: {"source": "ProofWiki, \"Partial Derivatives of x tan^-1 (x^2 + y)\"", "url": "https://proofwiki.org/wiki/Partial_Derivatives_of_x_tan^-1_(x^2_+_y)", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_19726_989dc3fbda : (deriv (fun x : ℝ => x * Real.arctan (x ^ 2 + 0)) 1 = Real.pi / 4 + 1) ∧
  ∀ x y : ℝ, deriv (fun y : ℝ => x * Real.arctan (x ^ 2 + y)) y =
    x / (1 + (x ^ 2 + y) ^ 2) := by
  constructor
  · have h := (hasDerivAt_id (1 : ℝ)).mul ((hasDerivAt_pow 2 (1 : ℝ)).arctan)
    have hf : (id * fun x : ℝ => Real.arctan (x ^ 2)) =
        (fun x : ℝ => x * Real.arctan (x ^ 2)) := by
      ext x; rfl
    have hh := h.deriv
    rw [hf] at hh
    norm_num [Real.arctan_one] at hh
    simpa only [add_zero] using hh
  · intro x y
    have hi : HasDerivAt (fun y : ℝ => x ^ 2 + y) 1 y := by
      simpa using (hasDerivAt_id y).const_add (x ^ 2)
    have ha := hi.arctan
    calc
      deriv (fun y : ℝ => x * Real.arctan (x ^ 2 + y)) y =
          x * deriv (fun y : ℝ => Real.arctan (x ^ 2 + y)) y := by
        rw [deriv_const_mul_field]
      _ = x / (1 + (x ^ 2 + y) ^ 2) := by
        rw [ha.deriv]
        ring
