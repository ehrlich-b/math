module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Union Distributes over Union\"", "url": "https://proofwiki.org/wiki/Union_Distributes_over_Union"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-fk224k4g.lean"], "exit": 0}, "proof_sha256": "bc36033d7f981866b74178913d48ae8a8452da79a1be446214f15a8bc15a24ca", "stored_at": "2026-11-24T13:00:33+00:00"}
-/

public section

/--
[[Definition:Set Union|Set union]] is [[Definition:Distributive Operation|distributive]] over itself:
:$\forall A, B, C: \paren {A \cup B} \cup \paren {A \cup C} = A \cup B \cup C = \paren {A \cup C} \cup \paren {B \cup C}$
where $A, B, C$ are [[Definition:Set|sets]].

Citation: {"source": "ProofWiki, \"Union Distributes over Union\"", "url": "https://proofwiki.org/wiki/Union_Distributes_over_Union", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5348_4f0a97eaec : ∀ {α : Type*} (A B C : Set α), ((A ∪ B) ∪ (A ∪ C) = A ∪ B ∪ C) ∧ (A ∪ B ∪ C = (A ∪ C) ∪ (B ∪ C)) := by
  intro α A B C; constructor <;> ext x <;> simp [or_assoc, or_left_comm, or_comm]
