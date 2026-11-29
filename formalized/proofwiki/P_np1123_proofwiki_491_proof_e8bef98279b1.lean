module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Center of Division Ring is Subfield\"", "url": "https://proofwiki.org/wiki/Center_of_Division_Ring_is_Subfield"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-_uerzxg0.lean"], "exit": 0}, "proof_sha256": "e8bef98279b1e3cce17e9978cff9d09e9f724bae6c71dc50e94dccf441350e67", "stored_at": "2026-11-24T16:00:55+00:00"}
-/

public section

/--
Let $\struct {K, +, \circ}$ be an [[Definition:Division Ring|division ring]].
Then $\map Z K$, the [[Definition:Center of Ring|center]] of $K$, is a [[Definition:Subfield|subfield]] of $K$.

Citation: {"source": "ProofWiki, \"Center of Division Ring is Subfield\"", "url": "https://proofwiki.org/wiki/Center_of_Division_Ring_is_Subfield", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_491_180f7cb635 : ∀ (K : Type*) [DivisionRing K], ∃ S : Subfield K, (S : Set K) = (Subring.center K : Set K) := by
  intro K
  exact ⟨(Subring.center K).toSubfield (fun x hx => Set.inv_mem_center hx), rfl⟩
