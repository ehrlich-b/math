module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Relative Complement inverts Subsets\"", "url": "https://proofwiki.org/wiki/Relative_Complement_inverts_Subsets"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-31hngqc8.lean"], "exit": 0}, "proof_sha256": "0669909de23dbf3706d1f3d5731af0dc44929a76e6a44dcb4e614460c05fadee", "stored_at": "2026-11-24T15:01:11+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $A \subseteq S, B \subseteq S$ be [[Definition:Subset|subsets]] of $S$.
Then:
:$A \subseteq B \iff \relcomp S B \subseteq \relcomp S A$
where $\complement_S$ denotes the [[Definition:Relative Complement|complement relative to $S$]].

Citation: {"source": "ProofWiki, \"Relative Complement inverts Subsets\"", "url": "https://proofwiki.org/wiki/Relative_Complement_inverts_Subsets", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7448_4fc4d4d90c : ∀ {α : Type*} (S A B : Set α), A ⊆ S → B ⊆ S → (A ⊆ B ↔ S \ B ⊆ S \ A) := by
  intro α S A B hAS hBS
  constructor
  · intro h x hx
    exact ⟨hx.1, fun hxa => hx.2 (h hxa)⟩
  · intro h x hxa
    by_contra hxb
    exact (h ⟨hAS hxa, hxb⟩).2 hxa
