module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Omega is Closed in Uncountable Closed Ordinal Space but not G-Delta Set\"", "url": "https://proofwiki.org/wiki/Omega_is_Closed_in_Uncountable_Closed_Ordinal_Space_but_not_G-Delta_Set"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zg8wj_kx.lean"], "exit": 0}, "proof_sha256": "3650c2c20985e73f5f6af896114363656b6cc3eabe7d8db90582ca8db1aed6e4", "stored_at": "2026-11-24T13:00:25+00:00"}
-/

public section

/--
Let $\Omega$ denote the first [[Definition:Uncountable Ordinal|uncountable ordinal]].
Let $\closedint 0 \Omega$ denote the [[Definition:Uncountable Closed Ordinal Space|closed ordinal space]] on $\Omega$.
Then $\set \Omega$ is a [[Definition:Closed Set (Topology)|closed set]] of $\closedint 0 \Omega$ but not a [[Definition:G-Delta Set|$G_\delta$ set]].

Citation: {"source": "ProofWiki, \"Omega is Closed in Uncountable Closed Ordinal Space but not G-Delta Set\"", "url": "https://proofwiki.org/wiki/Omega_is_Closed_in_Uncountable_Closed_Ordinal_Space_but_not_G-Delta_Set", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15304_c65a97304a : let Ω : Ordinal := Cardinal.ord (Cardinal.aleph 1); let X := {α : Ordinal // α ≤ Ω}; letI : TopologicalSpace X := TopologicalSpace.generateFrom (Set.range (fun a : X => Set.Iio a) ∪ Set.range (fun a : X => Set.Ioi a)); IsClosed ({⟨Ω, le_rfl⟩} : Set X) ∧ ¬ ∃ U : ℕ → Set X, (∀ n, IsOpen (U n)) ∧ (⋂ n, U n) = {⟨Ω, le_rfl⟩} := by
  classical
  let Ω : Ordinal := Cardinal.ord (Cardinal.aleph 1)
  let X := {α : Ordinal // α ≤ Ω}
  let G : Set (Set X) :=
    Set.range (fun a : X => Set.Iio a) ∪ Set.range (fun a : X => Set.Ioi a)
  let top : X := ⟨Ω, le_rfl⟩
  change @IsClosed X (TopologicalSpace.generateFrom G) ({top} : Set X) ∧
    ¬ ∃ U : ℕ → Set X,
      (∀ n, @IsOpen X (TopologicalSpace.generateFrom G) (U n)) ∧
        (⋂ n, U n) = {top}
  have tail_of_open : ∀ {V : Set X}, TopologicalSpace.GenerateOpen G V →
      top ∈ V → ∃ a : X, a < top ∧ ∀ x : X, a < x → x ∈ V := by
    intro V hV
    induction hV with
    | basic s hs =>
        intro htop
        rcases hs with hs | hs
        · rcases Set.mem_range.mp hs with ⟨a, rfl⟩
          change top < a at htop
          exact False.elim ((not_lt_of_ge (show a ≤ top from a.property)) htop)
        · rcases Set.mem_range.mp hs with ⟨a, rfl⟩
          change a < top at htop
          exact ⟨a, htop, fun x hx => hx⟩
    | univ =>
        intro _
        refine ⟨⟨0, zero_le⟩, ?_, ?_⟩
        · change (0 : Ordinal) < Ω
          exact Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)
        · intro x _
          exact Set.mem_univ x
    | inter s t hs ht ihs iht =>
        intro htop
        obtain ⟨a, ha, hsa⟩ := ihs htop.1
        obtain ⟨b, hb, htb⟩ := iht htop.2
        refine ⟨max a b, max_lt_iff.mpr ⟨ha, hb⟩, ?_⟩
        intro x hx
        exact ⟨hsa x ((le_max_left _ _).trans_lt hx),
          htb x ((le_max_right _ _).trans_lt hx)⟩
    | sUnion S hS ih =>
        intro htop
        rcases htop with ⟨s, hsS, hst⟩
        obtain ⟨a, ha, hsa⟩ := ih s hsS hst
        exact ⟨a, ha, fun x hx => Set.mem_sUnion.mpr ⟨s, hsS, hsa x hx⟩⟩
  constructor
  · have hcomp : ({top} : Set X)ᶜ = Set.Iio top := by
      ext x
      constructor
      · intro hx
        change x ≠ top at hx
        change x.val < Ω
        apply lt_of_le_of_ne x.property
        intro he
        apply hx
        exact Subtype.ext he
      · intro hx
        change x ≠ top
        intro he
        have hv : x.val = Ω := congrArg Subtype.val he
        change x.val < Ω at hx
        exact (ne_of_lt hx) hv
    have hopen : @IsOpen X (TopologicalSpace.generateFrom G) ({top} : Set X)ᶜ := by
      rw [hcomp]
      exact TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_union_left _ ⟨top, rfl⟩)
    simpa using
      (@isClosed_compl_iff X (TopologicalSpace.generateFrom G) (s := ({top} : Set X)ᶜ)).mpr hopen
  · intro h
    rcases h with ⟨U, hU, hEq⟩
    have htop : top ∈ (⋂ n, U n) := by rw [hEq]; simp
    have htop_n : ∀ n, top ∈ U n := fun n => Set.mem_iInter.mp htop n
    let a : ℕ → X := fun n => Classical.choose (tail_of_open (hU n) (htop_n n))
    have ha : ∀ n, a n < top := fun n =>
      (Classical.choose_spec (tail_of_open (hU n) (htop_n n))).1
    have htail : ∀ n x, a n < x → x ∈ U n := fun n x =>
      (Classical.choose_spec (tail_of_open (hU n) (htop_n n))).2 x
    have hbound : ∀ n, (a n).val < Ω := by
      intro n
      have han := ha n
      change (a n).val < Ω at han
      exact han
    let s : Ordinal := ⨆ n, (a n).val
    have hs : s < Ω := by
      have hs' : (⨆ n, (a n).val) < Ordinal.omega 1 := by
        apply Ordinal.iSup_lt_omega_one
        intro n
        simpa [Ω, Cardinal.ord_aleph] using hbound n
      simpa [s, Ω, Cardinal.ord_aleph] using hs'
    have hsuc : s + 1 < Ω := by
      have hlim := Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
      simpa [Ω] using hlim.succ_lt hs
    let x : X := ⟨s + 1, hsuc.le⟩
    have hax : ∀ n, a n < x := by
      intro n
      change (a n).val < s + 1
      exact (Ordinal.le_iSup (fun n : ℕ => (a n).val) n).trans_lt (lt_add_one s)
    have hx : x ∈ (⋂ n, U n) := by
      simp only [Set.mem_iInter]
      intro n
      exact htail n x (hax n)
    rw [hEq] at hx
    have heq : x = top := by simpa using hx
    have hxlt : x.val < Ω := by
      change s + 1 < Ω
      exact hsuc
    have hxval : x.val = Ω := congrArg Subtype.val heq
    exact (ne_of_lt hxlt) hxval
