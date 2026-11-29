module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Center is Element of Closed Ball\"", "url": "https://proofwiki.org/wiki/Center_is_Element_of_Closed_Ball"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ua_uoq32.lean"], "exit": 0}, "proof_sha256": "302f46fe208280fd1719f49b34118ec6b1b4cb8615c44ed97dca116a930dcafe", "stored_at": "2026-11-24T15:00:56+00:00"}
-/

public section

/--
Let $M = \struct {A, d}$ be a [[Definition:Metric Space|metric space]].
Let $a \in A$.
Let $\epsilon \in \R_{>0}$ be a [[Definition:Positive Real Number|positive real number]].
Let $\map { {B_\epsilon}^-} a$ be the [[Definition:Closed Ball|closed $\epsilon$-ball of $a$]] in $M$.
Then:
:$a \in \map {{B_\epsilon}^-} a$

Citation: {"source": "ProofWiki, \"Center is Element of Closed Ball\"", "url": "https://proofwiki.org/wiki/Center_is_Element_of_Closed_Ball", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18120_5edf1d659d : ∀ {A : Type*} [MetricSpace A] (a : A) (ε : ℝ), 0 < ε → a ∈ Metric.closedBall a ε := by
  intro A inst a ε hε
  simp [Metric.closedBall, dist_self, le_of_lt hε]
