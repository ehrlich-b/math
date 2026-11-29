module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Taxicab Metric is Metric\"", "url": "https://proofwiki.org/wiki/Taxicab_Metric_is_Metric"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-oclv8ged.lean"], "exit": 0}, "proof_sha256": "9405768cb83a67f78097c1d2b00dd4bb8ba76aa92e39c9b450e2e365604a2cde", "stored_at": "2026-11-24T13:00:38+00:00"}
-/

public section

/--
The [[Definition:Taxicab Metric|taxicab metric]] is a [[Definition:Metric|metric]].

Citation: {"source": "ProofWiki, \"Taxicab Metric is Metric\"", "url": "https://proofwiki.org/wiki/Taxicab_Metric_is_Metric", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1381_b1c3690fe8 : ∃ d : ℝ × ℝ → ℝ × ℝ → ℝ, (∀ x y, d x y = |x.1 - y.1| + |x.2 - y.2|) ∧ (∀ x, d x x = 0) ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧ (∀ x y, d x y = 0 → x = y) := by
  refine ⟨fun x y => |x.1 - y.1| + |x.2 - y.2|, ?_⟩
  constructor
  · intro x y
    rfl
  constructor
  · intro x
    simp
  constructor
  · intro x y
    positivity
  constructor
  · intro x y
    dsimp
    simp only [abs_sub_comm]
  constructor
  · intro x y z
    dsimp
    calc
      |x.1 - z.1| + |x.2 - z.2| ≤
          (|x.1 - y.1| + |y.1 - z.1|) + (|x.2 - y.2| + |y.2 - z.2|) :=
        add_le_add (abs_sub_le _ _ _) (abs_sub_le _ _ _)
      _ = (|x.1 - y.1| + |x.2 - y.2|) + (|y.1 - z.1| + |y.2 - z.2|) := by ring
  · intro x y h
    dsimp at h
    have hn1 := abs_nonneg (x.1 - y.1)
    have hn2 := abs_nonneg (x.2 - y.2)
    have h1 : |x.1 - y.1| = 0 := by linarith
    have h2 : |x.2 - y.2| = 0 := by linarith
    have e1 : x.1 = y.1 := sub_eq_zero.mp (abs_eq_zero.mp h1)
    have e2 : x.2 = y.2 := sub_eq_zero.mp (abs_eq_zero.mp h2)
    exact Prod.ext e1 e2
