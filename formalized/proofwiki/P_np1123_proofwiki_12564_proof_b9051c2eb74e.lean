module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Intersection of Ideals with Suprema Succeed Element equals Way Below Closure of Element\"", "url": "https://proofwiki.org/wiki/Intersection_of_Ideals_with_Suprema_Succeed_Element_equals_Way_Below_Closure_of_Element"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-wn3kv52r.lean"], "exit": 0}, "proof_sha256": "b9051c2eb74e486b238ced409f67fcbbc5f69d87204128d81c32c8bbab3da0e5", "stored_at": "2026-11-24T15:00:54+00:00"}
-/

public section

/--
Let $L = \left({S, \vee, \wedge, \preceq}\right)$ be a [[Definition:Complete Lattice|complete lattice]].
Let $x \in S$.
Then
:$\displaystyle \bigcap \left\{ {I \in \mathit{Ids}: x \preceq \sup I}\right\} = x^\ll$
where $\mathit{Ids}$ denotes the [[Definition:Set of Sets|set]] of all [[Definition:Ideal in Ordered Set|ideals]] in $L$.

Citation: {"source": "ProofWiki, \"Intersection of Ideals with Suprema Succeed Element equals Way Below Closure of Element\"", "url": "https://proofwiki.org/wiki/Intersection_of_Ideals_with_Suprema_Succeed_Element_equals_Way_Below_Closure_of_Element", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12564_434b11c89b : ∀ (S : Type*) [CompleteLattice S] (x : S),
  (⋂ I : {I : Order.Ideal S // x ≤ sSup (I : Set S)}, (I.1 : Set S)) =
    {y : S | ∀ D : Set S, D.Nonempty → DirectedOn (· ≤ ·) D →
      x ≤ sSup D → ∃ d ∈ D, y ≤ d} := by
  intro S _ x
  ext y
  constructor
  · intro hy
    simp only [Set.mem_iInter] at hy
    intro D hDne hDdir hxs
    let J : Order.Ideal S :=
      ⟨⟨{a | ∃ d ∈ D, a ≤ d}, by
        intro a b hab hb
        change ∃ d ∈ D, a ≤ d at hb
        rcases hb with ⟨d, hd, had⟩
        exact ⟨d, hd, le_trans hab had⟩⟩,
        by
          rcases hDne with ⟨d, hd⟩
          exact ⟨d, ⟨d, hd, le_rfl⟩⟩,
        by
          intro a ha b hb
          change (∃ d ∈ D, a ≤ d) at ha
          change (∃ d ∈ D, b ≤ d) at hb
          rcases ha with ⟨da, hda, hla⟩
          rcases hb with ⟨db, hdb, hlb⟩
          rcases hDdir da hda db hdb with ⟨d, hd, hda', hdb'⟩
          exact ⟨d, ⟨d, hd, le_rfl⟩, le_trans hla hda', le_trans hlb hdb'⟩⟩
    have hsub : D ⊆ (J : Set S) := by
      intro d hd
      change ∃ e ∈ D, d ≤ e
      exact ⟨d, hd, le_rfl⟩
    have hj : x ≤ sSup (J : Set S) :=
      le_trans hxs (sSup_le fun d hd => le_sSup (hsub hd))
    have hyJ : y ∈ (J : Set S) := hy ⟨J, hj⟩
    change ∃ d ∈ D, y ≤ d at hyJ
    exact hyJ
  · intro hy
    change ∀ D : Set S, D.Nonempty → DirectedOn (· ≤ ·) D →
      x ≤ sSup D → ∃ d ∈ D, y ≤ d at hy
    apply Set.mem_iInter.mpr
    intro I
    rcases hy (I.1 : Set S) I.1.nonempty I.1.directed I.2 with ⟨d, hd, hyd⟩
    exact I.1.lower hyd hd
