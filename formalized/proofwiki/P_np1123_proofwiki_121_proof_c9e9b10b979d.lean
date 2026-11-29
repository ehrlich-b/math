module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Group has Latin Square Property\"", "url": "https://proofwiki.org/wiki/Group_has_Latin_Square_Property"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o8rl5p39.lean"], "exit": 0}, "proof_sha256": "c9e9b10b979d338751006a6f7edddb4407010c0423a39f332491f829852b1c10", "stored_at": "2026-11-24T14:00:36+00:00"}
-/

public section

/--
Let $\struct {G, \circ}$ be a [[Definition:Group|group]].
Then $G$ satisfies the [[Definition:Latin Square Property|Latin square property]].
That is, for all $a, b \in G$, there exists a [[Definition:Unique|unique]] $g \in G$ such that $a \circ g = b$.
Similarly, there exists a [[Definition:Unique|unique]] $h \in G$ such that $h \circ a = b$.

Citation: {"source": "ProofWiki, \"Group has Latin Square Property\"", "url": "https://proofwiki.org/wiki/Group_has_Latin_Square_Property", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_121_1fb24bbdab : ∀ {G : Type*} [Group G] (a b : G), (∃! g : G, a * g = b) ∧ (∃! h : G, h * a = b) := by
  intro G _ a b
  constructor
  · refine ⟨a⁻¹ * b, ?_, ?_⟩
    · simp
    · intro g hg
      exact mul_left_cancel (hg.trans (by simp))
  · refine ⟨b * a⁻¹, ?_, ?_⟩
    · simp
    · intro h hh
      exact mul_right_cancel (hh.trans (by simp))
