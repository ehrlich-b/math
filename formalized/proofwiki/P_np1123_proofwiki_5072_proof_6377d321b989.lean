module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Trichotomy is Antireflexive\"", "url": "https://proofwiki.org/wiki/Trichotomy_is_Antireflexive"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-fk28vu07.lean"], "exit": 0}, "proof_sha256": "6377d321b989e2523052b10ffb0e20cd007a382cd8648ff67f3ee9be6191ebb2", "stored_at": "2026-11-24T13:00:32+00:00"}
-/

public section

/--
Let $\RR$ be a [[Definition:Trichotomy|trichotomy]].
Then $\RR$ is an [[Definition:Antireflexive Relation|antireflexive relation]].

Citation: {"source": "ProofWiki, \"Trichotomy is Antireflexive\"", "url": "https://proofwiki.org/wiki/Trichotomy_is_Antireflexive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5072_ebedecfbae : ∀ (α : Type) (R : α → α → Prop),
    (∀ x y, (R x y ∨ x = y ∨ R y x) ∧
      ¬ (R x y ∧ x = y) ∧ ¬ (x = y ∧ R y x) ∧ ¬ (R y x ∧ R x y)) →
    ∀ x, ¬ R x x := by
  intro α R h x hxx
  exact (h x x).2.1 ⟨hxx, rfl⟩
