module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Inscribing Regular Hexagon in Circle\"", "url": "https://proofwiki.org/wiki/Inscribing_Regular_Hexagon_in_Circle"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-_omvqqcr.lean"], "exit": 0}, "proof_sha256": "4431ff08db47d296716f3015341fff3ede029e663305517fb3304958e007dd48", "stored_at": "2026-11-24T15:01:05+00:00"}
-/

public section

/--
In a given [[Definition:Circle|circle]], it is possible to [[Definition:Polygon Inscribed in Circle|inscribe]] a [[Definition:Regular Hexagon|regular hexagon]].
{{:Euclid:Proposition/IV/15}}

Citation: {"source": "ProofWiki, \"Inscribing Regular Hexagon in Circle\"", "url": "https://proofwiki.org/wiki/Inscribing_Regular_Hexagon_in_Circle", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3521_0003a8fb9c : ∀ (center : ℝ × ℝ) (radius : ℝ), 0 < radius → ∃ vertices : Fin 6 → ℝ × ℝ, (∀ i, ((vertices i).1 - center.1) ^ 2 + ((vertices i).2 - center.2) ^ 2 = radius ^ 2) ∧ Function.Injective vertices ∧ (∀ i, ((vertices i).1 - (vertices (i + 1)).1) ^ 2 + ((vertices i).2 - (vertices (i + 1)).2) ^ 2 = radius ^ 2) ∧ (∀ i, ((vertices i).1 - center.1) * ((vertices (i + 1)).2 - center.2) - ((vertices i).2 - center.2) * ((vertices (i + 1)).1 - center.1) > 0) := by
  intro center radius hr
  let t : ℝ := Real.sqrt 3
  let vertices : Fin 6 → ℝ × ℝ := fun i =>
    match i.val with
    | 0 => (center.1 + radius, center.2)
    | 1 => (center.1 + radius / 2, center.2 + radius * t / 2)
    | 2 => (center.1 - radius / 2, center.2 + radius * t / 2)
    | 3 => (center.1 - radius, center.2)
    | 4 => (center.1 - radius / 2, center.2 - radius * t / 2)
    | 5 => (center.1 + radius / 2, center.2 - radius * t / 2)
    | _ => (center.1, center.2)
  have ht2 : t ^ 2 = 3 := by
    dsimp [t]
    exact Real.sq_sqrt (by norm_num)
  have htpos : 0 < t := by
    dsimp [t]
    positivity
  have hscale : radius ^ 2 * t ^ 2 = 3 * radius ^ 2 := by rw [ht2]; ring
  have hrt : 0 < radius ^ 2 * t := mul_pos (sq_pos_of_pos hr) htpos
  have hstep : 0 < radius ^ 2 * t / 2 := by positivity
  refine ⟨vertices, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [vertices] <;> nlinarith [ht2, hscale]
  · intro i j hij
    apply Fin.ext
    fin_cases i <;> fin_cases j
    all_goals
      first
      | (norm_num; done)
      | exfalso
        dsimp [vertices] at hij
        simp only [Prod.mk.injEq] at hij
        rcases hij with ⟨h₁, h₂⟩
        nlinarith [hr, htpos, ht2, hscale, hrt]
  · intro i
    fin_cases i <;> simp [vertices] <;> nlinarith [ht2, hscale]
  · intro i
    fin_cases i <;> simp [vertices] <;> nlinarith [ht2, hscale, hstep]
