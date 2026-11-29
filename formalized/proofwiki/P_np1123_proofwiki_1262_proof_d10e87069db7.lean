module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Relative Homotopy is Equivalence Relation\"", "url": "https://proofwiki.org/wiki/Relative_Homotopy_is_Equivalence_Relation"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-40prj7_9.lean"], "exit": 0}, "proof_sha256": "d10e87069db73d829fbfe5bc558d96c08fd7f8ceba21f4b25d6f24c8af91774d", "stored_at": "2026-11-24T13:00:31+00:00"}
-/

public section

/--
Let $X$ and $Y$ be [[Definition:Topological Space|topological spaces]].
Let $K \subseteq X$ be a (possibly [[Definition:Empty Set|empty]]) [[Definition:Subset|subset]] of $X$.
Let $\map \CC {X, Y}$ be the set of all [[Definition:Continuous Mapping (Topology)|continuous mappings]] from $X$ to $Y$.
Define a [[Definition:Relation|relation]] $\sim$ on $\map \CC {X, Y}$ as:
:$f \sim g$ {{iff}} $f$ and $g$ are [[Definition:Relative Homotopy|homotopic relative to $K$]].
Then $\sim$ is an [[Definition:Equivalence Relation|equivalence relation]].

Citation: {"source": "ProofWiki, \"Relative Homotopy is Equivalence Relation\"", "url": "https://proofwiki.org/wiki/Relative_Homotopy_is_Equivalence_Relation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1262_e71f12371a : ∀ (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] (K : Set X), let C := {f : X → Y // Continuous f}; let rel : C → C → Prop := fun f g => ∃ h : {H : Set.Icc (0 : ℝ) 1 × X → Y // Continuous H}, (∀ x, h.1 (⟨0, by norm_num⟩, x) = f.1 x) ∧ (∀ x, h.1 (⟨1, by norm_num⟩, x) = g.1 x) ∧ (∀ t x, x ∈ K → h.1 (t, x) = f.1 x); Equivalence rel := by
  intro X Y instX instY K
  let C := {f : X → Y // Continuous f}
  let rel : C → C → Prop := fun f g =>
    ∃ h : {H : Set.Icc (0 : ℝ) 1 × X → Y // Continuous H},
      (∀ x, h.1 (⟨0, by norm_num⟩, x) = f.1 x) ∧
      (∀ x, h.1 (⟨1, by norm_num⟩, x) = g.1 x) ∧
      (∀ t x, x ∈ K → h.1 (t, x) = f.1 x)
  change Equivalence rel
  constructor
  · intro f
    refine ⟨⟨fun p => f.1 p.2, f.2.comp continuous_snd⟩, ?_, ?_, ?_⟩
    · intro x; rfl
    · intro x; rfl
    · intro t x hx; rfl
  · intro f g hfg
    rcases hfg with ⟨h, h0, h1, hK⟩
    let r : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨1 - t.1, by constructor <;> nlinarith [t.2.1, t.2.2]⟩
    have hr : Continuous r :=
      Continuous.subtype_mk (by fun_prop) (by
        intro t
        constructor
        · linarith [t.2.2]
        · linarith [t.2.1])
    have hfgK : ∀ x, x ∈ K → g.1 x = f.1 x := by
      intro x hx
      calc
        g.1 x = h.1 (⟨1, by norm_num⟩, x) := (h1 x).symm
        _ = f.1 x := hK ⟨1, by norm_num⟩ x hx
    refine ⟨⟨fun p => h.1 (r p.1, p.2), h.2.comp ((hr.comp continuous_fst).prodMk continuous_snd)⟩,
      ?_, ?_, ?_⟩
    · intro x
      simpa [r] using h1 x
    · intro x
      simpa [r] using h0 x
    · intro t x hx
      calc
        h.1 (r t, x) = f.1 x := hK (r t) x hx
        _ = g.1 x := (hfgK x hx).symm
  · intro f g k hfg hgk
    rcases hfg with ⟨h, h0, h1, hK⟩
    rcases hgk with ⟨j, j0, j1, jK⟩
    let a : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨min (2 * t.1) 1, by
        constructor
        · exact le_min (mul_nonneg (by norm_num) t.2.1) (by norm_num)
        · exact min_le_right _ _⟩
    let b : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun t =>
      ⟨max (2 * t.1 - 1) 0, by
        constructor
        · exact le_max_right _ _
        · exact max_le (by nlinarith [t.2.2]) (by norm_num)⟩
    have ha : Continuous a :=
      Continuous.subtype_mk (by fun_prop) (by
        intro t
        constructor
        · exact le_min (mul_nonneg (by norm_num) t.2.1) (by norm_num)
        · exact min_le_right _ _)
    have hb : Continuous b :=
      Continuous.subtype_mk (by fun_prop) (by
        intro t
        constructor
        · exact le_max_right _ _
        · exact max_le (by nlinarith [t.2.2]) (by norm_num))
    let A : Set.Icc (0 : ℝ) 1 × X → Y := fun p => h.1 (a p.1, p.2)
    let B : Set.Icc (0 : ℝ) 1 × X → Y := fun p => j.1 (b p.1, p.2)
    have hA : Continuous A := h.2.comp ((ha.comp continuous_fst).prodMk continuous_snd)
    have hB : Continuous B := j.2.comp ((hb.comp continuous_fst).prodMk continuous_snd)
    have hfront : ∀ p ∈ frontier {p : Set.Icc (0 : ℝ) 1 × X | p.1.1 ≤ (1 / 2 : ℝ)},
        A p = B p := by
      intro p hp
      have hp' := (continuous_subtypeVal.comp continuous_fst).frontier_preimage_subset
        (Set.Iic (1 / 2 : ℝ)) hp
      have hval : p.1.1 = (1 / 2 : ℝ) := by
        have hv : p.1.1 ∈ frontier (Set.Iic (1 / 2 : ℝ)) := hp'
        have hv' : p.1.1 ∈ ({(1 / 2 : ℝ)} : Set ℝ) :=
          frontier_Iic_subset _ hv
        simpa using hv'
      have hae : a p.1 = ⟨1, by norm_num⟩ := by
        apply Subtype.ext
        dsimp [a]
        rw [hval]
        norm_num
      have hbe : b p.1 = ⟨0, by norm_num⟩ := by
        apply Subtype.ext
        dsimp [b]
        rw [hval]
        norm_num
      change h.1 (a p.1, p.2) = j.1 (b p.1, p.2)
      rw [hae, hbe, h1 p.2, j0 p.2]
    let H : Set.Icc (0 : ℝ) 1 × X → Y := fun p =>
      if p.1.1 ≤ (1 / 2 : ℝ) then A p else B p
    have hH : Continuous H := by
      dsimp [H]
      exact hA.if hfront hB
    have hfgK : ∀ x, x ∈ K → g.1 x = f.1 x := by
      intro x hx
      calc
        g.1 x = h.1 (⟨1, by norm_num⟩, x) := (h1 x).symm
        _ = f.1 x := hK ⟨1, by norm_num⟩ x hx
    refine ⟨⟨H, hH⟩, ?_, ?_, ?_⟩
    · intro x
      simp only [H]
      rw [ite_eq_left (by norm_num)]
      change h.1 (a ⟨0, by norm_num⟩, x) = f.1 x
      have ha0 : a ⟨0, by norm_num⟩ = ⟨0, by norm_num⟩ := by
        apply Subtype.ext
        simp [a]
      rw [ha0, h0 x]
    · intro x
      simp only [H]
      rw [ite_eq_right (by norm_num)]
      change j.1 (b ⟨1, by norm_num⟩, x) = k.1 x
      have hb1 : b ⟨1, by norm_num⟩ = ⟨1, by norm_num⟩ := by
        apply Subtype.ext
        norm_num [b]
      rw [hb1, j1 x]
    · intro t x hx
      dsimp [H]
      split_ifs with ht
      · exact hK (a t) x hx
      · calc
          j.1 (b t, x) = g.1 x := jK (b t) x hx
          _ = f.1 x := hfgK x hx
