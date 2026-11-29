module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Order of Cyclic Group equals Order of Generator\"", "url": "https://proofwiki.org/wiki/Order_of_Cyclic_Group_equals_Order_of_Generator"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-pzgcrcpq.lean"], "exit": 0}, "proof_sha256": "5adda6427f1c2c92879df37efce9eeaff63ca97c24bb434db5c8ef9a30a427c7", "stored_at": "2026-11-24T15:01:17+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Finite Group|finite]] [[Definition:Cyclic Group|cyclic group]] which is [[Definition:Generator of Cyclic Group|generated]] by $a \in G$.
Then:
:$\order a = \order G$
where:
:$\order a$ denotes the [[Definition:Order of Group Element|order]] of $a$ in $G$
:$\order G$ denotes the [[Definition:Order of Structure|order]] of $G$.

Citation: {"source": "ProofWiki, \"Order of Cyclic Group equals Order of Generator\"", "url": "https://proofwiki.org/wiki/Order_of_Cyclic_Group_equals_Order_of_Generator", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12884_f74ac7485f : ∀ (G : Type*) [Group G] [Finite G] (a : G), Subgroup.zpowers a = ⊤ → orderOf a = Nat.card G := by
  intro G _ _ a h
  exact orderOf_eq_card_of_zpowers_eq_top h
