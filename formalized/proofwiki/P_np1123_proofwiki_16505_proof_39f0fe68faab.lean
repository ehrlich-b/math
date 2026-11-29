module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Bijection between S x T and T x S\"", "url": "https://proofwiki.org/wiki/Bijection_between_S_x_T_and_T_x_S"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-bl3jmeo_.lean"], "exit": 0}, "proof_sha256": "39f0fe68faab5933c54dd5fcad4f31997ce1c2f3e42fdc7f920cd9144df56652", "stored_at": "2026-11-24T16:01:03+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]].
Let $S \times T$ be the [[Definition:Cartesian Product|Cartesian product]] of $S$ and $T$.
Then there exists a [[Definition:Bijection|bijection]] from $S \times T$ to $T \times S$.

Citation: {"source": "ProofWiki, \"Bijection between S x T and T x S\"", "url": "https://proofwiki.org/wiki/Bijection_between_S_x_T_and_T_x_S", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16505_53165c7446 : ∀ {α β : Type*} (S : Set α) (T : Set β), Nonempty (↥(S ×ˢ T) ≃ ↥(T ×ˢ S)) := by
  intro α β S T
  exact ⟨
    { toFun := fun x => ⟨(x.1.2, x.1.1), ⟨x.2.2, x.2.1⟩⟩
      invFun := fun x => ⟨(x.1.2, x.1.1), ⟨x.2.2, x.2.1⟩⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro x; apply Subtype.ext; simp }⟩
