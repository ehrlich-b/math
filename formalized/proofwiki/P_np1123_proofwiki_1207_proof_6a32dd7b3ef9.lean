module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Negative of Infimum is Supremum of Negatives\"", "url": "https://proofwiki.org/wiki/Negative_of_Infimum_is_Supremum_of_Negatives"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ff0mm7z9.lean"], "exit": 0}, "proof_sha256": "6a32dd7b3ef98eea73126e9b2b36ef605190eefc3a075e941ebedc4bc6545d67", "stored_at": "2026-11-24T17:00:43+00:00"}
-/

public section

/--
Let $T$ be a [[Definition:Non-Empty Set|non-empty]] [[Definition:Subset|subset]] of the [[Definition:Real Number|real numbers]] $\R$.
Let $T$ be [[Definition:Bounded Below Set|bounded below]].
Then:
: $(1): \quad \set {x \in \R: -x \in T}$ is [[Definition:Bounded Above Set|bounded above]]
: $(2): \quad \displaystyle -\inf_{x \mathop \in T} x = \map {\sup_{x \mathop \in T} } {-x}$
where $\sup$ and $\inf$ denote the [[Definition:Supremum of Subset of Real Numbers|supremum]] and [[Definition:Infimum of Subset of Real Numbers|infimum]] respectively.

Citation: {"source": "ProofWiki, \"Negative of Infimum is Supremum of Negatives\"", "url": "https://proofwiki.org/wiki/Negative_of_Infimum_is_Supremum_of_Negatives", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1207_a25a107f31 : ∀ T : Set ℝ, T.Nonempty → BddBelow T → BddAbove {x : ℝ | -x ∈ T} ∧ -sInf T = sSup ((fun x : ℝ => -x) '' T) := by
  intro T hne hb
  rcases hb with ⟨a, ha⟩
  constructor
  · refine ⟨-a, fun _ hx => ?_⟩
    simpa using neg_le_neg (ha hx)
  · rw [← Real.sSup_neg]
    congr 1
    ext x
    simp
