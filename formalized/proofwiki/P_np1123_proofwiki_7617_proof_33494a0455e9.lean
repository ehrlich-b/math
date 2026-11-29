module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Finite Character for Sets of Mappings\"", "url": "https://proofwiki.org/wiki/Finite_Character_for_Sets_of_Mappings"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-u0bzh70r.lean"], "exit": 0}, "proof_sha256": "33494a0455e95884fcb67169b8009d74533a84037a6f267be48eb8939d90cbe4", "stored_at": "2026-11-24T14:00:32+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]].
Let $\mathcal F$ be a [[Definition:Set|set]] of [[Definition:Mapping|mappings]] from [[Definition:Subset|subsets]] of $S$ to $T$.
That is, let $\mathcal F$ be a [[Definition:Set|set]] of [[Definition:Partial Mapping|partial mappings]] from $S$ to $T$.
Then the following are equivalent:
{{begin-axiom}}
{{axiom | n = 1
        | t = $\mathcal F$ has finite character in the sense of [[Definition:Finite Character/Mappings]].
}}
{{axiom | n = 2
        | t = $\mathcal F$ has finite character as a [[Definition:Set|set]] of [[Definition:Subset|subsets]] of $S \times T$ in the sense of [[Definition:Finite Character]].
}}
{{end-axiom}}

Citation: {"source": "ProofWiki, \"Finite Character for Sets of Mappings\"", "url": "https://proofwiki.org/wiki/Finite_Character_for_Sets_of_Mappings", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7617_8f1d12c544 : ∀ {S T : Type*} (F : Set (S → Option T)),
      ((∀ f : S → Option T, f ∈ F ↔
          ∀ g : S → Option T,
            ({x : S | g x ≠ none} : Set S).Finite →
            (∀ x : S, g x = none ∨ g x = f x) → g ∈ F) ↔
        let G : Set (Set (S × T)) :=
          {A | ∃ f : S → Option T, f ∈ F ∧
            A = {p : S × T | f p.1 = some p.2}}
        ∀ A : Set (S × T), A ∈ G ↔
          ∀ E : Set (S × T), E.Finite → E ⊆ A → E ∈ G) := by
  classical
  intro S T F
  let gr : (S → Option T) → Set (S × T) := fun f => {p | f p.1 = some p.2}
  let G : Set (Set (S × T)) := {A | ∃ f, f ∈ F ∧ A = gr f}
  let restr : (S → Option T) → Set (S × T) → S → Option T :=
    fun f E x => if x ∈ Prod.fst '' E then f x else none
  have hrestr_rel : ∀ f E x, restr f E x = none ∨ restr f E x = f x := by
    intro f E x
    by_cases hx : x ∈ Prod.fst '' E
    · right
      change (if x ∈ Prod.fst '' E then f x else none) = f x
      rw [ite_eq_left hx]
    · left
      change (if x ∈ Prod.fst '' E then f x else none) = none
      rw [ite_eq_right hx]
  have hrestr_support : ∀ f E, E.Finite → ({x | restr f E x ≠ none} : Set S).Finite := by
    intro f E hE
    apply (hE.image Prod.fst).subset
    intro x hx
    change restr f E x ≠ none at hx
    by_contra hx'
    have : restr f E x = none := by
      change (if x ∈ Prod.fst '' E then f x else none) = none
      rw [ite_eq_right hx']
    exact hx this
  have hrestr_graph : ∀ f E, E ⊆ gr f → gr (restr f E) = E := by
    intro f E hsub
    ext p
    rcases p with ⟨x, y⟩
    constructor
    · intro hp
      change restr f E x = some y at hp
      have hx : x ∈ Prod.fst '' E := by
        by_contra hn
        change (if x ∈ Prod.fst '' E then f x else none) = some y at hp
        rw [ite_eq_right hn] at hp
        cases hp
      rcases (Set.mem_image Prod.fst E x).mp hx with ⟨q, hq, hqfst⟩
      rcases q with ⟨a, b⟩
      change a = x at hqfst
      subst x
      have hf : f a = some b := hsub hq
      have ha : a ∈ Prod.fst '' E :=
        (Set.mem_image Prod.fst E a).2 ⟨(a, b), hq, rfl⟩
      have hp' : f a = some y := by
        change (if a ∈ Prod.fst '' E then f a else none) = some y at hp
        rw [ite_eq_left ha] at hp
        exact hp
      have hby : b = y := Option.some.inj (hf.symm.trans hp')
      subst y
      exact hq
    · intro hp
      have hx : x ∈ Prod.fst '' E := (Set.mem_image Prod.fst E x).2 ⟨(x, y), hp, rfl⟩
      have hf : f x = some y := hsub hp
      change (if x ∈ Prod.fst '' E then f x else none) = some y
      rw [ite_eq_left hx, hf]
  have hgraph_finite : ∀ f, ({x | f x ≠ none} : Set S).Finite → (gr f).Finite := by
    intro f hdom
    have himg : Prod.fst '' gr f = {x | f x ≠ none} := by
      ext x
      constructor
      · rintro ⟨⟨a, b⟩, hp, hax⟩
        change f a = some b at hp
        change a = x at hax
        subst x
        simp [hp]
      · intro hx
        cases hf : f x with
        | none => exact (hx hf).elim
        | some y => exact ⟨(x, y), hf, rfl⟩
    have himfin : (Prod.fst '' gr f).Finite := by
      rw [himg]
      exact hdom
    apply himfin.of_finite_image
    intro p hp q hq hpq
    rcases p with ⟨x, y⟩
    rcases q with ⟨x', z⟩
    change x = x' at hpq
    subst x'
    change f x = some y at hp
    change f x = some z at hq
    have hyz : y = z := Option.some.inj (hp.symm.trans hq)
    subst z
    rfl
  have hgraph_injective : ∀ {f g}, gr f = gr g → f = g := by
    intro f g h
    funext x
    cases hf : f x with
    | none =>
      cases hg : g x with
      | none => rfl
      | some y =>
        have hh := congrArg (fun X : Set (S × T) => (x, y) ∈ X) h
        simp [gr, hf, hg] at hh
    | some y =>
      cases hg : g x with
      | none =>
        have hh := congrArg (fun X : Set (S × T) => (x, y) ∈ X) h
        simp [gr, hf, hg] at hh
      | some z =>
        have hh := congrArg (fun X : Set (S × T) => (x, y) ∈ X) h
        simp [gr, hf, hg] at hh
        simp [hh]
  have hgraph_subset : ∀ f g, (∀ x, g x = none ∨ g x = f x) → gr g ⊆ gr f := by
    intro f g h p hp
    rcases p with ⟨x, y⟩
    change g x = some y at hp
    change f x = some y
    rcases h x with hn | heq
    · rw [hn] at hp
      cases hp
    · rw [← heq]
      exact hp
  change ((∀ f : S → Option T, f ∈ F ↔
      ∀ g : S → Option T, ({x : S | g x ≠ none} : Set S).Finite →
        (∀ x : S, g x = none ∨ g x = f x) → g ∈ F) ↔
    ∀ A : Set (S × T), A ∈ G ↔
      ∀ E : Set (S × T), E.Finite → E ⊆ A → E ∈ G)
  constructor
  · intro hF A
    constructor
    · rintro ⟨f, hf, rfl⟩ E hE hEA
      let g := restr f E
      have hgf : gr g = E := hrestr_graph f E hEA
      have hgfin : ({x | g x ≠ none} : Set S).Finite := by
        simpa [g] using hrestr_support f E hE
      have hgF : g ∈ F := (hF f).1 hf g hgfin (fun x => hrestr_rel f E x)
      exact ⟨g, hgF, hgf.symm⟩
    · intro hsmall
      have hfun : ∀ x y z, (x, y) ∈ A → (x, z) ∈ A → y = z := by
        intro x y z hxy hxz
        have hpair : ({(x, y), (x, z)} : Set (S × T)) ∈ G := by
          apply hsmall
          · simp
          · intro p hp
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
            rcases hp with hp | hp
            · simpa [hp] using hxy
            · simpa [hp] using hxz
        rcases hpair with ⟨k, hk, hEq⟩
        have hky : k x = some y := by
          have : (x, y) ∈ gr k := by
            rw [← hEq]
            simp
          exact this
        have hkz : k x = some z := by
          have : (x, z) ∈ gr k := by
            rw [← hEq]
            simp
          exact this
        exact Option.some.inj (hky.symm.trans hkz)
      let f : S → Option T := fun x =>
        if hx : ∃ y, (x, y) ∈ A then some (Classical.choose hx) else none
      have hchoose : ∀ x y, (x, y) ∈ A → f x = some y := by
        intro x y hxy
        have hx : ∃ z, (x, z) ∈ A := ⟨y, hxy⟩
        have hcy : Classical.choose hx = y := hfun x _ _ (Classical.choose_spec hx) hxy
        simp [f, hx, hcy]
      have hgrf : gr f = A := by
        ext p
        rcases p with ⟨x, y⟩
        constructor
        · intro hp
          change f x = some y at hp
          by_cases hx : ∃ z, (x, z) ∈ A
          · have hcy : Classical.choose hx = y := by
              have hh := hp
              simp [f, hx] at hh
              exact hh
            simpa [hcy] using (Classical.choose_spec hx : (x, Classical.choose hx) ∈ A)
          · simp [f, hx] at hp
        · exact hchoose x y
      have hf : f ∈ F := (hF f).2 (by
        intro g hfin hrel
        have hgf : gr g ⊆ A := by
          rw [← hgrf]
          exact hgraph_subset f g hrel
        have hgG : gr g ∈ G := hsmall (gr g) (hgraph_finite g hfin) hgf
        rcases hgG with ⟨k, hk, hEq⟩
        have hkg : k = g := (hgraph_injective hEq).symm
        simpa [hkg] using hk)
      exact ⟨f, hf, hgrf.symm⟩
  · intro hG f
    constructor
    · intro hf g hfin hrel
      have hgf : gr g ⊆ gr f := hgraph_subset f g hrel
      have hggfin : (gr g).Finite := hgraph_finite g hfin
      have hgg : gr g ∈ G := (hG (gr f)).1 ⟨f, hf, rfl⟩ (gr g) hggfin hgf
      rcases hgg with ⟨k, hk, hEq⟩
      have hkg : k = g := (hgraph_injective hEq).symm
      simpa [hkg] using hk
    · intro hlocal
      have hsmall : ∀ E : Set (S × T), E.Finite → E ⊆ gr f → E ∈ G := by
        intro E hE hsub
        let g := restr f E
        have hgfin : ({x | g x ≠ none} : Set S).Finite := by
          simpa [g] using hrestr_support f E hE
        have hgF : g ∈ F := hlocal g hgfin (by
          intro x
          exact hrestr_rel f E x)
        have hge : gr g = E := hrestr_graph f E hsub
        exact ⟨g, hgF, hge.symm⟩
      have hff : gr f ∈ G := (hG (gr f)).2 hsmall
      rcases hff with ⟨g, hg, hEq⟩
      have hgf : g = f := (hgraph_injective hEq).symm
      simpa [hgf] using hg
