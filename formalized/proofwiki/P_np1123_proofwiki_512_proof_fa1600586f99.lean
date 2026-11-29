module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Trivial Quotient Group is Quotient Group\"", "url": "https://proofwiki.org/wiki/Trivial_Quotient_Group_is_Quotient_Group"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-x7w31hov.lean"], "exit": 0}, "proof_sha256": "fa1600586f998e501982500df51d32ac493371db6d3498ae077eae4bb4fc0c04", "stored_at": "2026-11-24T15:01:08+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Group|group]].
Then the [[Definition:Trivial Quotient Group|trivial quotient group]]:
:$G / \set {e_G} \cong G$
where:
:$\cong$ denotes [[Definition:Group Isomorphism|group isomorphism]]
:$e_G$ denotes the [[Definition:Identity Element|identity element]] of $G$
is a [[Definition:Quotient Group|quotient group]].

Citation: {"source": "ProofWiki, \"Trivial Quotient Group is Quotient Group\"", "url": "https://proofwiki.org/wiki/Trivial_Quotient_Group_is_Quotient_Group", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_512_3052506159 : ∀ (G : Type*) [Group G], Nonempty ((G ⧸ (⊥ : Subgroup G)) ≃* G) := by
  intro G
  exact ⟨QuotientGroup.quotientBot⟩
