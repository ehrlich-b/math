module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ideals equal Filters in Dual Ordered Set\"", "url": "https://proofwiki.org/wiki/Ideals_equal_Filters_in_Dual_Ordered_Set"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ursxcx99.lean"], "exit": 0}, "proof_sha256": "ee4ba99a01b56ac11d13f0ef8b13f7eb3f6e072dda9bc9323d9c4864fbfd9d22", "stored_at": "2026-11-24T16:00:53+00:00"}
-/

public section

/--
Let $L_1 = \left({S, \preceq_1}\right)$ be an [[Definition:Ordered Set|ordered set]].
Let $L_2 = \left({S, \preceq_2}\right)$ be a [[Definition:Dual Ordered Set|dual ordered set]] of $L_1$.
Then $\mathit{Ids}\left({L_1}\right) = \mathit{Filt}\left({L_2}\right)$
where
:$\mathit{Filt}\left({L_2}\right)$ denotes the [[Definition:Set of Sets|set]] of all [[Definition:Filter|filters]] of $L_2$,
:$\mathit{Ids}\left({L_1}\right)$ denotes the [[Definition:Set of Sets|set]] of all [[Definition:Ideal (Order Theory)|ideals]] of $L_1$.

Citation: {"source": "ProofWiki, \"Ideals equal Filters in Dual Ordered Set\"", "url": "https://proofwiki.org/wiki/Ideals_equal_Filters_in_Dual_Ordered_Set", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14321_4fff0355fa : ∀ (α : Type*) (r₁ r₂ : α → α → Prop), (∀ x, r₁ x x) → (∀ x y, r₁ x y → r₁ y x → x = y) → (∀ x y z, r₁ x y → r₁ y z → r₁ x z) → (∀ x y, r₂ x y ↔ r₁ y x) → ({s : Set α | (∀ x ∈ s, ∀ y, r₁ y x → y ∈ s) ∧ s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, ∃ z ∈ s, r₁ x z ∧ r₁ y z}) = {s : Set α | (∀ x ∈ s, ∀ y, r₂ x y → y ∈ s) ∧ s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, ∃ z ∈ s, r₂ z x ∧ r₂ z y} := by
  intro α r₁ r₂ hRefl hAnti hTrans hDual
  ext s
  constructor
  · rintro ⟨hclosed, hne, hdir⟩
    refine ⟨?_, hne, ?_⟩
    · intro x hx y hxy
      exact hclosed x hx y ((hDual x y).mp hxy)
    · intro x hx y hy
      obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
      exact ⟨z, hz, (hDual z x).mpr hxz, (hDual z y).mpr hyz⟩
  · rintro ⟨hclosed, hne, hdir⟩
    refine ⟨?_, hne, ?_⟩
    · intro x hx y hyx
      exact hclosed x hx y ((hDual x y).mpr hyx)
    · intro x hx y hy
      obtain ⟨z, hz, hzx, hzy⟩ := hdir x hx y hy
      exact ⟨z, hz, (hDual z x).mp hzx, (hDual z y).mp hzy⟩
