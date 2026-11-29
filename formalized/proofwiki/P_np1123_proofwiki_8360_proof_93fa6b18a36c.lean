module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Trivial Group Action is Group Action\"", "url": "https://proofwiki.org/wiki/Trivial_Group_Action_is_Group_Action"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3mvjg7ma.lean"], "exit": 0}, "proof_sha256": "93fa6b18a36cdfc7eabfa70d80cf4d47e66119613f6ac8fb7474c6cd4ed99845", "stored_at": "2026-11-24T15:01:12+00:00"}
-/

public section

/--
Let $\struct {G, \circ}$ be a [[Definition:Group|group]] whose [[Definition:Identity Element|identity]] is $e$.
Let $S$ be a [[Definition:Set|set]].
Let $*: G \times S \to S$ be the [[Definition:Trivial Group Action|trivial group action]]:
:$\forall \tuple {g, s} \in G \times S: g * s = s$
Then $*$ is indeed a [[Definition:Group Action|group action]].

Citation: {"source": "ProofWiki, \"Trivial Group Action is Group Action\"", "url": "https://proofwiki.org/wiki/Trivial_Group_Action_is_Group_Action", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8360_e128262ad1 : ∀ (G S : Type*) [Group G] (star : G × S → S), (∀ g s, star (g, s) = s) → (∀ s, star ((1 : G), s) = s) ∧ ∀ g h s, star (g * h, s) = star (g, star (h, s)) := by
  intro G S inst star htriv
  exact ⟨htriv 1, fun g k s => by simp only [htriv]⟩
