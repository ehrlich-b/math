module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Initial Segment Determined by Smallest Element is Empty\"", "url": "https://proofwiki.org/wiki/Initial_Segment_Determined_by_Smallest_Element_is_Empty"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ahmuy2da.lean"], "exit": 0}, "proof_sha256": "2412f00f399e4338ab09571da3854a955803180b144cfde9d6e2697ff0a48c65", "stored_at": "2026-11-24T15:00:59+00:00"}
-/

public section

/--
Let $\left({S, \preceq}\right)$ be a [[Definition:Well-Ordered Set|well-ordered set]], where $S$ is [[Definition:Non-Empty Set|non-empty]].
Let $s_0 = \min S$, the [[Definition:Smallest Element|smallest element]] of $S$.
Then the [[Definition:Initial Segment|initial segment determined by $s_0$]], $S_{s_0}$, is [[Definition:Empty Set|empty]].

Citation: {"source": "ProofWiki, \"Initial Segment Determined by Smallest Element is Empty\"", "url": "https://proofwiki.org/wiki/Initial_Segment_Determined_by_Smallest_Element_is_Empty", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15943_901d25a0b5 : ∀ {α : Type*} [LinearOrder α] (S : Set α), (∀ T : Set α, (T ∩ S).Nonempty → ∃ m ∈ T ∩ S, ∀ x ∈ T ∩ S, m ≤ x) → S.Nonempty → ∃ s₀ ∈ S, (∀ x ∈ S, s₀ ≤ x) ∧ ({x : α | x ∈ S ∧ x < s₀} : Set α) = ∅ := by
  intro α _ S hmin hn
  have hnonempty : (Set.univ ∩ S).Nonempty := by
    simpa using hn
  obtain ⟨m, hm, hleast⟩ := hmin Set.univ hnonempty
  refine ⟨m, hm.2, ?_, ?_⟩
  · intro x hx
    exact hleast x ⟨Set.mem_univ x, hx⟩
  · ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨hx, hxm⟩
      exact (not_lt_of_ge (hleast x ⟨Set.mem_univ x, hx⟩)) hxm
    · intro h
      exact False.elim h
