module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Separability in Uncountable Particular Point Space\"", "url": "https://proofwiki.org/wiki/Separability_in_Uncountable_Particular_Point_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4w6q0jq0.lean"], "exit": 0}, "proof_sha256": "577f2bd173021ed817a19b33519e18ef2d9a907ce9f19dc53ab251cec5be9f9e", "stored_at": "2026-11-24T15:01:05+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau_p}$ be an [[Definition:Uncountable Particular Point Topology|uncountable particular point space]].
Let $H = S \setminus \set p$ where $\setminus$ denotes [[Definition:Set Difference|set difference]].
Then $H$ is not [[Definition:Separable Space|separable]].

Citation: {"source": "ProofWiki, \"Separability in Uncountable Particular Point Space\"", "url": "https://proofwiki.org/wiki/Separability_in_Uncountable_Particular_Point_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3121_a8c61aa0e4 : ∀ (S : Type*) [TopologicalSpace S] (p : S),
  ¬ Set.Countable (Set.univ : Set S) →
  (∀ U : Set S, IsOpen U ↔ U = ∅ ∨ p ∈ U) →
  ¬ (∃ D : Set {x : S // x ≠ p}, D.Countable ∧ closure D = Set.univ) := by
  intro S _ p hunc hopen
  rintro ⟨D, hD, hclosure⟩
  have hDuniv : D = Set.univ := by
    ext x
    constructor
    · simp
    · intro _
      have hxcl : x ∈ closure D := by
        rw [hclosure]
        simp
      rw [mem_closure_iff] at hxcl
      have hopenx : IsOpen ({x} : Set {x : S // x ≠ p}) := by
        apply isOpen_induced_iff.mpr
        refine ⟨({p} ∪ {x.1}), (hopen _).2 (Or.inr (by simp)), ?_⟩
        ext y
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro (hy | hy)
          · exact (y.property hy).elim
          · exact Subtype.ext hy
        · intro hy
          exact Or.inr (congrArg Subtype.val hy)
      obtain ⟨y, hyx, hyD⟩ := hxcl {x} hopenx (by simp)
      have hy : y = x := by simpa using hyx
      simpa [hy] using hyD
  have hH : Set.Countable (Set.univ : Set {x : S // x ≠ p}) := by
    rw [← hDuniv]
    exact hD
  have hS : Set.Countable (Set.univ : Set S) := by
    have hrange : Set.Countable (Subtype.val '' (Set.univ : Set {x : S // x ≠ p})) :=
      hH.image Subtype.val
    have hcover : (Set.univ : Set S) =
        (Subtype.val '' (Set.univ : Set {x : S // x ≠ p})) ∪ {p} := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_image, Set.mem_singleton_iff,
        true_iff]
      by_cases hx : x = p
      · exact Or.inr hx
      · exact Or.inl ⟨⟨x, hx⟩, trivial, rfl⟩
    rw [hcover]
    exact hrange.union (Set.countable_singleton p)
  exact hunc hS
