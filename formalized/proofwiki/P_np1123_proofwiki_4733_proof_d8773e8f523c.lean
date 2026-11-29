module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set is Infinite iff exist Subsets of all Finite Cardinalities\"", "url": "https://proofwiki.org/wiki/Set_is_Infinite_iff_exist_Subsets_of_all_Finite_Cardinalities"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-urxc04jk.lean"], "exit": 0}, "proof_sha256": "d8773e8f523ca71297d13c881bd8e57884954d46ebf006d67242914119126fb8", "stored_at": "2026-11-24T14:00:38+00:00"}
-/

public section

/--
A [[Definition:Set|set]] $S$ is [[Definition:Infinite Set|infinite]] {{iff}} for all $n \in \N$, there exists a [[Definition:Subset|subset]] of $S$ whose [[Definition:Cardinality|cardinality]] is $n$.

Citation: {"source": "ProofWiki, \"Set is Infinite iff exist Subsets of all Finite Cardinalities\"", "url": "https://proofwiki.org/wiki/Set_is_Infinite_iff_exist_Subsets_of_all_Finite_Cardinalities", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4733_1f65d300d1 : ∀ {α : Type*} (S : Set α), S.Infinite ↔ ∀ n : ℕ, ∃ t : Finset α, (↑t : Set α) ⊆ S ∧ t.card = n := by
  intro α S
  constructor
  · intro h n
    exact h.exists_subset_card_eq n
  · intro h
    classical
    by_contra hS
    have hfin : S.Finite := by
      change ¬ ¬ S.Finite at hS
      exact not_not.mp hS
    let n := hfin.toFinset.card + 1
    obtain ⟨t, hsub, hcard⟩ := h n
    have hst : t ⊆ hfin.toFinset := by
      intro x hx
      apply hfin.mem_toFinset.mpr
      exact hsub (by simpa using hx)
    have hle := Finset.card_le_card hst
    omega
