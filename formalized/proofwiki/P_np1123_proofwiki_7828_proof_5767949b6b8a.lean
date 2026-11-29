module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Quotient Structure of Abelian Group is Abelian Group\"", "url": "https://proofwiki.org/wiki/Quotient_Structure_of_Abelian_Group_is_Abelian_Group"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ok40ro7k.lean"], "exit": 0}, "proof_sha256": "5767949b6b8a11108ac6b143e4180d124be8df0030a881d2cad77a3b6f8b845a", "stored_at": "2026-11-24T14:00:34+00:00"}
-/

public section

/--
Let $\RR$ be a [[Definition:Congruence Relation|congruence relation]] on an [[Definition:Abelian Group|abelian group]] $\struct {G, \circ}$.
Then the [[Definition:Quotient Structure|quotient structure]] $\struct {G / \RR, \circ_\RR}$ is an [[Definition:Abelian Group|abelian group]].

Citation: {"source": "ProofWiki, \"Quotient Structure of Abelian Group is Abelian Group\"", "url": "https://proofwiki.org/wiki/Quotient_Structure_of_Abelian_Group_is_Abelian_Group", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7828_42fe2b9956 : ∀ (G : Type*) [CommGroup G] (N : Subgroup G), ∀ a b : G ⧸ N, a * b = b * a := by
  intros
  exact mul_comm _ _
