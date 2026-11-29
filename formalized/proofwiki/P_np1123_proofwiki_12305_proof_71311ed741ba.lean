module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Lower Closure of Directed Subset is Ideal\"", "url": "https://proofwiki.org/wiki/Lower_Closure_of_Directed_Subset_is_Ideal"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-youujj6_.lean"], "exit": 0}, "proof_sha256": "71311ed741ba35dc6cd9f066df6cd40afb8600294f1e7c0d4c676b2aef4ffaf4", "stored_at": "2026-11-24T15:00:58+00:00"}
-/

public section

/--
Let $\mathscr S = \left({S, \preceq}\right)$ be an [[Definition:Ordered Set|ordered set]].
Let $D$ be a [[Definition:Directed Subset|directed subset]] of $S$.
Then
:$D^\preceq$ is an [[Definition:Ideal in Ordered Set|ideal]] in $\mathscr S$
where $D^\preceq$ denotes the [[Definition:Lower Closure/Set|lower closure]] of $D$.

Citation: {"source": "ProofWiki, \"Lower Closure of Directed Subset is Ideal\"", "url": "https://proofwiki.org/wiki/Lower_Closure_of_Directed_Subset_is_Ideal", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12305_dcd08eba93 : ∀ (α : Type*) [PartialOrder α] (D : Set α), (∃ d, d ∈ D) → DirectedOn (· ≤ ·) D → (∃ x, (∃ d ∈ D, x ≤ d)) ∧ (∀ x, (∃ d ∈ D, x ≤ d) → ∀ y, y ≤ x → (∃ d ∈ D, y ≤ d)) ∧ DirectedOn (· ≤ ·) {x : α | ∃ d ∈ D, x ≤ d} := by
  rintro α _ D ⟨d, hd⟩ hdir
  refine ⟨⟨d, d, hd, le_rfl⟩, ?_, ?_⟩
  · rintro x ⟨d, hd, hxd⟩ y hyx
    exact ⟨d, hd, le_trans hyx hxd⟩
  · rintro x ⟨dx, hdx, hxdx⟩ y ⟨dy, hdy, hydy⟩
    obtain ⟨z, hz, hdxz, hdyz⟩ := hdir dx hdx dy hdy
    exact ⟨z, ⟨z, hz, le_rfl⟩, le_trans hxdx hdxz, le_trans hydy hdyz⟩
