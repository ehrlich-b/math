module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ordinal Equal to Rank\"", "url": "https://proofwiki.org/wiki/Ordinal_Equal_to_Rank"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-31bsstt3.lean"], "exit": 0}, "proof_sha256": "c037a88c0e54037ce7454fb97583f15791b4d4378e089d98ba46002d6dda2ef5", "stored_at": "2026-11-24T12:00:44+00:00"}
-/

public section

/--
Let $x$ be an [[Definition:Ordinal|ordinal]].
Let $S$ be a [[Definition:Small Class|small class]].
Let $V \left({ x }\right)$ denote the [[Definition:Von Neumann Hierarchy|von Neumann hierarchy]] on the [[Definition:Ordinal|ordinal]] $x$.
Then $x$ equals the [[Definition:Rank (Set Theory)|rank]] of $S$ [[Definition:Iff|iff]] $S \in V \left({x+1}\right) \land S \notin V \left({x}\right)$.

Citation: {"source": "ProofWiki, \"Ordinal Equal to Rank\"", "url": "https://proofwiki.org/wiki/Ordinal_Equal_to_Rank", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5588_57270a1842 : ∀ (x : Ordinal) (S : PSet), x = S.rank ↔ S.rank < x + 1 ∧ ¬ S.rank < x := by
  intro x S
  constructor
  · rintro rfl
    simp
  · rintro ⟨h₁, h₂⟩
    exact le_antisymm (le_of_not_gt h₂) (by simpa using h₁)
