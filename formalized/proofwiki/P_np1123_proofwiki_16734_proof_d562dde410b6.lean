module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sequence is Bounded in Norm iff Bounded in Metric/Necessary Condition\"", "url": "https://proofwiki.org/wiki/Sequence_is_Bounded_in_Norm_iff_Bounded_in_Metric/Necessary_Condition"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9h69y9xd.lean"], "exit": 0}, "proof_sha256": "d562dde410b6cfe93466e0123b96589c09cc4a9c582057137c1b57451884adc5", "stored_at": "2026-11-24T16:01:13+00:00"}
-/

public section

/--
Let $\struct {R, \norm {\,\cdot\,}} $ be a [[Definition:Normed Division Ring|normed division ring]].
Let $d$ be the [[Definition:Metric Induced by Norm on Division Ring|metric induced]] on $R$ be the [[Definition:Norm on Division Ring|norm]] $\norm {\,\cdot\,}$.
Let $\sequence {x_n}$ be a [[Definition:Sequence|sequence in $R$]].
Let $\sequence {x_n} $ be a [[Definition:Bounded Sequence in Normed Division Ring|bounded sequence]] in the [[Definition:Normed Division Ring|normed division ring]] $\struct {R, \norm {\,\cdot\,}}$
Then:
:$\sequence {x_n} $ is a [[Definition:Bounded Sequence in Metric Space|bounded sequence]] in the [[Definition:Metric Space|metric space]] $\struct {R, d}$

Citation: {"source": "ProofWiki, \"Sequence is Bounded in Norm iff Bounded in Metric/Necessary Condition\"", "url": "https://proofwiki.org/wiki/Sequence_is_Bounded_in_Norm_iff_Bounded_in_Metric/Necessary_Condition", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16734_afb69d85e0 : ∀ (R : Type*) [NormedDivisionRing R] (x : ℕ → R), (∃ C : ℝ, ∀ n, ‖x n‖ ≤ C) → ∃ C : ℝ, ∀ m n, dist (x m) (x n) ≤ C := by
  intro R _ x h
  rcases h with ⟨C, hC⟩
  refine ⟨2 * C, fun m n => ?_⟩
  calc
    dist (x m) (x n) = ‖x m - x n‖ := dist_eq_norm _ _
    _ ≤ ‖x m‖ + ‖x n‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (hC m) (hC n)
    _ = 2 * C := by ring
