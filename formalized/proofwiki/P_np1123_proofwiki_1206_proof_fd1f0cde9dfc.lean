module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Negative of Supremum is Infimum of Negatives\"", "url": "https://proofwiki.org/wiki/Negative_of_Supremum_is_Infimum_of_Negatives"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-n3yuqso4.lean"], "exit": 0}, "proof_sha256": "fd1f0cde9dfc76c94d09c9bc3fabd7cce9604b3102a625866314eddb5d831615", "stored_at": "2026-11-24T15:00:54+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Subset|subset]] of the [[Definition:Real Number|real numbers]] $\R$.
Let $S$ be [[Definition:Bounded Above Set|bounded above]].
Then:
:$(1): \quad \set {x \in \R: -x \in S}$ is [[Definition:Bounded Below Set|bounded below]]
:$(2): \quad \displaystyle -\sup_{x \mathop \in S} x = \map {\inf_{x \mathop \in S} } {-x}$
where $\sup$ and $\inf$ denote the [[Definition:Supremum of Subset of Real Numbers|supremum]] and [[Definition:Infimum of Subset of Real Numbers|infimum]] respectively.

Citation: {"source": "ProofWiki, \"Negative of Supremum is Infimum of Negatives\"", "url": "https://proofwiki.org/wiki/Negative_of_Supremum_is_Infimum_of_Negatives", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1206_a026d461b4 : ∀ S : Set ℝ, BddAbove S → BddBelow {x : ℝ | -x ∈ S} ∧ -sSup S = sInf ((fun x : ℝ => -x) '' S) := by
  intro S hS
  constructor
  · rcases hS with ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    intro x hx
    simpa using neg_le_neg (ha hx)
  · rw [Set.image_neg_eq_neg, Real.sInf_neg]
