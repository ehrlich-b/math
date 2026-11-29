module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Identity Elements occupy Diagonal of Cayley Table in Inverse Row Form\"", "url": "https://proofwiki.org/wiki/Identity_Elements_occupy_Diagonal_of_Cayley_Table_in_Inverse_Row_Form"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-dl7frkbd.lean"], "exit": 0}, "proof_sha256": "3323c437f7942437452daaefb9758d8d05385b76c56c95593130811c0edf6e0d", "stored_at": "2026-11-24T16:00:52+00:00"}
-/

public section

/--
Let $\struct {G, \circ}$ be a [[Definition:Finite Group|finite group]].
Let $\CC$ be a [[Definition:Cayley Table|Cayley table]] for $\struct {G, \circ}$ presented in [[Definition:Inverse Row form of Cayley Table for Group|inverse row form]].
Then all the [[Definition:Entry of Cayley Table|entries]] in the [[Definition:Main Diagonal|main diagonal]] of $\CC$
are instances of the [[Definition:Identity Element|identity element]].

Citation: {"source": "ProofWiki, \"Identity Elements occupy Diagonal of Cayley Table in Inverse Row Form\"", "url": "https://proofwiki.org/wiki/Identity_Elements_occupy_Diagonal_of_Cayley_Table_in_Inverse_Row_Form", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12839_d15052ce23 : ∀ (G : Type*) [Group G] [Finite G] (CC : G → G → G), (∀ a b : G, CC a b = a⁻¹ * b) → ∀ a : G, CC a a = 1 := by
  intro G _ _ CC h a
  simp [h]
