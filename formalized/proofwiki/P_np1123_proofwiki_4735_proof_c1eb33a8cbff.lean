module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set Difference with Proper Subset\"", "url": "https://proofwiki.org/wiki/Set_Difference_with_Proper_Subset"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-hqypxfm6.lean"], "exit": 0}, "proof_sha256": "c1eb33a8cbff7b42c14c2fd48606333d995a3667d736361c5956a4a53d27641c", "stored_at": "2026-11-24T14:00:38+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $T \subsetneq S$ be a [[Definition:Proper Subset|proper subset]] of $S$.

Let $S \setminus T$ denote the [[Definition:Set Difference|set difference]] between $S$ and $T$.
Then:
:$S \setminus T \ne \O$
where $\O$ denotes the [[Definition:Empty Set|empty set]].

Citation: {"source": "ProofWiki, \"Set Difference with Proper Subset\"", "url": "https://proofwiki.org/wiki/Set_Difference_with_Proper_Subset", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4735_0ceadcf65d : ∀ {α : Type*} (S T : Set α), T ⊂ S → S \ T ≠ ∅ := by
  intro α S T h he
  apply h.2
  intro x hx
  by_contra hxT
  have hxDiff : x ∈ S \ T := by
    change x ∈ S ∧ x ∉ T
    exact ⟨hx, hxT⟩
  rw [he] at hxDiff
  exact hxDiff
