module

public import Unified.Correctness
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace Unified

theorem bound_succ (F : Table) (t : ℕ) : bound F (t + 1) = bound F t + F.maxOffset := by
  simp [bound, Nat.add_mul, Nat.add_assoc]

theorem modulus_le_bound (F : Table) (t : ℕ) : F.modulus ≤ bound F t := Nat.le_add_right ..

theorem offset_le_max (F : Table) (x : ℕ) : (F.row x).offset ≤ F.maxOffset :=
  Finset.le_sup (f := fun r => (F.rows r).offset) (Finset.mem_univ _)

theorem cut_compose {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (c v z : ℕ) :
    cut k v (cut a c z) = cut (a * k) (c + a * v) z := by
  apply le_antisymm
  · rw [cut_le_iff hk, cut_le_iff ha]
    have H := (cut_le_iff (Nat.mul_pos ha hk) (c + a * v) z _).mp le_rfl
    rw [Nat.mul_add, ← Nat.mul_assoc]
    omega
  · rw [cut_le_iff (Nat.mul_pos ha hk)]
    have H := (cut_le_iff ha c z _).mp ((cut_le_iff hk v (cut a c z) _).mp le_rfl)
    rw [Nat.mul_add, ← Nat.mul_assoc] at H
    omega

theorem transport_bound {m b k g c v : ℕ} (hm : m ≤ b) (hc : c < k * b) (hv : v < g) :
    c + m * k * v < (k * g) * b := by
  have H₁ : m * k * v ≤ k * b * v := by
    rw [Nat.mul_comm m k]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  have H₂ : k * b * v + k * b ≤ k * g * b := by
    rw [← Nat.mul_succ, Nat.mul_right_comm _ g]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hv)
  omega

theorem child_bound (F : Table) (t : ℕ) (p q : Cursor) (g n v : ℕ)
    (hj : F.jump p = .live g n q) (hv : v < g)
    (hp : p.value < p.numerator * bound F t) :
    q.value + n * v < q.numerator * bound F (t + 1) := by
  obtain ⟨a, c, ha, hr, hn, _, _, hq⟩ := live_data F p hj
  have hf := (live_factors F p hj).2.2
  have hc : c ≤ F.maxOffset := by simpa [hr, Row.offset] using offset_le_max F p.value
  have hrep : F.modulus * (p.value / F.modulus) ≤ p.value :=
    Nat.mul_div_le _ _
  have h₁ : F.modulus * q.value < n * bound F t + F.modulus * c := by
    rw [hq, hn, Nat.mul_add]
    have H := (Nat.mul_le_mul_left a hrep).trans_lt (Nat.mul_lt_mul_of_pos_left hp ha)
    rw [← Nat.mul_assoc, Nat.mul_comm a F.modulus, Nat.mul_assoc] at H
    rw [Nat.mul_assoc a p.numerator]
    omega
  have h₂ : F.modulus * n * v + n * bound F t ≤ n * g * bound F t := by
    have H₁ := Nat.mul_le_mul_right (n * v) (modulus_le_bound F t)
    have H₂ := Nat.mul_le_mul_left (n * bound F t) (Nat.succ_le_of_lt hv)
    rw [Nat.mul_succ] at H₂
    calc
      _ ≤ bound F t * (n * v) + n * bound F t := by
        rw [Nat.mul_assoc]
        exact Nat.add_le_add_right H₁ _
      _ = n * bound F t * v + n * bound F t := by ring
      _ ≤ _ := H₂.trans_eq (by ring)
  have h₃ := Nat.mul_le_mul_left F.modulus (hc.trans
    (by simpa using Nat.mul_le_mul_right F.maxOffset q.positive : F.maxOffset ≤ q.numerator * F.maxOffset))
  apply Nat.lt_of_mul_lt_mul_left (a := F.modulus)
  rw [Nat.mul_add, bound_succ, Nat.mul_add q.numerator, Nat.mul_add F.modulus,
    ← Nat.mul_assoc F.modulus q.numerator, hf, ← Nat.mul_assoc F.modulus n]
  omega

/-- Finite carriers for the arithmetic information retained at each layer.
The last carrier bounds numerators at time zero and just after digit exposure. -/
structure Envelope (F : Table) where
  periods : ℕ → Finset ℕ
  numerators : ℕ → Finset ℕ
  scales : ℕ → Finset ℕ
  anchors : ℕ → Finset ℕ
  initial : 1 ∈ periods 0 ∧ 1 ∈ numerators 0 ∧ 1 ∈ scales 0 ∧ 1 ∈ anchors 0
  numerator_scale : ∀ t p, p ∈ numerators t → p ∈ scales t
  period_step : ∀ t p q g n Q, F.jump p = .live g n q → p.numerator ∈ numerators t →
    Q ∈ periods t → Q * g ∈ periods (t + 1)
  numerator_step : ∀ t p q g n, F.jump p = .live g n q → p.numerator ∈ numerators t →
    q.numerator ∈ numerators (t + 1)
  scale_step : ∀ t p q g n k, F.jump p = .live g n q → p.numerator ∈ numerators t →
    k ∈ scales t → k * g ∈ scales (t + 1)
  anchor_step : ∀ t p q g n, F.jump p = .live g n q → p.numerator ∈ numerators t →
    1 < g → q.numerator ∈ anchors (t + 1)
  anchor_mono : ∀ t, anchors t ⊆ anchors (t + 1)

def targets (L U A B : ℕ) : Finset ℕ := {L, U + 1, A, B + 1}

def AllowedCut (F : Table) (E : Envelope F) (L U A B t h : ℕ) : Prop :=
  ∃ z ∈ targets L U A B, ∃ k ∈ E.scales t,
    0 < k ∧ ∃ c < k * bound F t, h = cut (F.modulus * k) c z

theorem cut_split (F : Table) (E : Envelope F) {L U A B t h g n v : ℕ} {p q : Cursor}
    (H : AllowedCut F E L U A B t h) (hj : F.jump p = .live g n q)
    (hp : p.numerator ∈ E.numerators t) (hv : v < g) :
    AllowedCut F E L U A B (t + 1) (cut g v h) := by
  obtain ⟨z, hz, k, hk, hk', c, hc, rfl⟩ := H
  have hg : 0 < g := by omega
  refine ⟨z, hz, k * g, E.scale_step t p q g n k hj hp hk, Nat.mul_pos hk' hg,
    c + F.modulus * k * v, ?_, ?_⟩
  · exact (transport_bound (modulus_le_bound F t) hc hv).trans_le
      (Nat.mul_le_mul_left _ (by rw [bound_succ]; omega))
  · rw [cut_compose (Nat.mul_pos F.modulus_pos hk') hg, Nat.mul_assoc]

def advanceFrom (F : Table) (root : Cursor) : ℕ → Option Cursor
  | 0 => some root
  | age + 1 => (advanceFrom F root age).bind F.advance

theorem fold_exposure_bound (F : Table) (xs : List Cursor) (R : ℕ) :
    R ≤ xs.foldl (fun R p =>
      match F.jump p with
      | .live g _ q => if 1 < g then max R q.numerator else R
      | _ => R) R := by
  induction xs generalizing R with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    refine (show R ≤ _ from ?_).trans (ih _)
    split
    · split
      · exact Nat.le_max_left _ _
      · rfl
    · rfl

theorem exposure_mono (F : Table) (t : ℕ) : F.exposureLimit t ≤ F.exposureLimit (t + 1) :=
  fold_exposure_bound F _ _

theorem one_le_exposure (F : Table) (t : ℕ) : 1 ≤ F.exposureLimit t := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih.trans (exposure_mono F t)

theorem exposure_step (F : Table) (xs : List Cursor) (R : ℕ) {p q : Cursor} {g n : ℕ}
    (hm : p ∈ xs) (hj : F.jump p = .live g n q) (hg : 1 < g) :
    q.numerator ≤ xs.foldl (fun R p =>
      match F.jump p with
      | .live g _ q => if 1 < g then max R q.numerator else R
      | _ => R) R := by
  induction xs generalizing R with
  | nil => simp at hm
  | cons x xs ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · simp only [List.foldl_cons, hj, if_pos hg]
      exact (Nat.le_max_right _ _).trans (fold_exposure_bound F _ _)
    · exact ih _ hm

def Good (F : Table) (E : Envelope F) (L U A B t : ℕ) (s : State) : Prop :=
  s.period ∈ E.periods t ∧ s.cursor.numerator ∈ E.numerators t ∧
  s.cursor.value < s.cursor.numerator * bound F t ∧
  AllowedCut F E L U A B t s.interval.lo ∧ AllowedCut F E L U A B t s.interval.hi ∧
  (∃ u coefficients, LivePrefix F t s.cursor s.period u coefficients) ∧
  ∃ age ≤ t, ∃ root : Cursor, root.numerator ∈ E.anchors t ∧
    root.value < F.exposureLimit t * bound F t ∧ advanceFrom F root age = some s.cursor

theorem packet_state {s : State} {w : ℕ} {e : Entry} (he : e ∈ packet s w) : e.1 = s := by
  unfold packet at he
  split at he
  · exact congrArg Prod.fst (List.mem_singleton.mp he)
  · simp at he

theorem initialized_good (F : Table) (E : Envelope F) (L U A B : ℕ) {e : Entry}
    (he : e ∈ initialEntries F L U) : Good F E L U A B 0 e.1 := by
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
  rw [packet_state he]
  have hR : r < bound F 0 := by simpa [bound] using List.mem_range.mp hr
  refine ⟨E.initial.1, E.initial.2.1, by simpa, ?_, ?_, ?_,
    0, by simp, ⟨1, r, by decide⟩, E.initial.2.2.2, by simpa [Table.exposureLimit], rfl⟩
  · exact ⟨L, by simp [targets], 1, E.initial.2.2.1, by decide, r, by simpa, by simp [Interval.pull]⟩
  · exact ⟨U + 1, by simp [targets], 1, E.initial.2.2.1, by decide, r, by simpa, by simp [Interval.pull]⟩
  · exact ⟨r, [], .initial r (List.mem_range.mp hr)⟩

theorem survivor_cuts (F : Table) (E : Envelope F) (L U A B t : ℕ) (p : Cursor) (I : Interval)
    (byTime : Bool) (he : p.numerator ∈ E.numerators t)
    (hc : p.value < p.numerator * bound F t)
    (hl : AllowedCut F E L U A B t I.lo) (hu : AllowedCut F E L U A B t I.hi)
    (K : Interval)
    (hK : K ∈ (if byTime then I.remove ((⟨A, B + 1⟩ : Interval).pull (p.scale F) p.value)
      else [I])) :
    AllowedCut F E L U A B t K.lo ∧ AllowedCut F E L U A B t K.hi := by
  let J := (⟨A, B + 1⟩ : Interval).pull (p.scale F) p.value
  have ha : AllowedCut F E L U A B t J.lo :=
    ⟨A, by simp [targets], p.numerator, E.numerator_scale t _ he, p.positive, p.value, hc, rfl⟩
  have hb : AllowedCut F E L U A B t J.hi :=
    ⟨B + 1, by simp [targets], p.numerator, E.numerator_scale t _ he, p.positive, p.value, hc, rfl⟩
  cases byTime
  · simp at hK
    subst K
    exact ⟨hl, hu⟩
  · change K ∈ I.remove J at hK
    unfold Interval.remove at hK
    split at hK
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl
      · exact ⟨hl, by simpa [min_def] using
          (show AllowedCut F E L U A B t (if I.hi ≤ J.lo then I.hi else J.lo) by split <;> assumption)⟩
      · exact ⟨by simpa [max_def] using
          (show AllowedCut F E L U A B t (if I.lo ≤ J.hi then J.hi else I.lo) by split <;> assumption), hu⟩
    · simp at hK
      subst K
      exact ⟨hl, hu⟩

theorem forward_good (F : Table) (E : Envelope F) (byTime : Bool) (L U A B t remaining : ℕ)
    (s : State) (w : ℕ) (hs : Good F E L U A B t s) {e : Entry}
    (he : e ∈ (forward F byTime A B (remaining + 1) s w).2) :
    Good F E L U A B (t + 1) e.1 := by
  obtain ⟨hQ, hP, hC, hl, hu, ⟨u, coefficients, hp⟩, age, hage, root, hroot, hval, hadv⟩ := hs
  simp only [forward, Nat.succ_ne_zero, if_false] at he
  cases hj : F.jump s.cursor with
  | halt => simp [hj] at he
  | constant c => split at he <;> simp_all
  | live g n q =>
    simp only [hj] at he
    obtain ⟨I, hI, he⟩ := List.mem_flatMap.mp he
    obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
    rw [packet_state he]
    have ⟨hlo, hhi⟩ := survivor_cuts F E L U A B t s.cursor s.interval byTime hP hC hl hu I hI
    have hv' := List.mem_range.mp hv
    have hc := child_bound F t s.cursor q g n v hj hv' hC
    refine ⟨E.period_step t _ _ _ _ _ hj hP hQ, E.numerator_step t s.cursor q g n hj hP, hc,
      cut_split F E hlo hj hP hv', cut_split F E hhi hj hP hv', ?_, ?_⟩
    · exact ⟨_, _, hp.step hj hv'⟩
    · by_cases hg : g = 1
      · have hv₀ : v = 0 := by omega
        subst g v
        refine ⟨age + 1, by omega, root, E.anchor_mono t hroot,
          hval.trans_le (Nat.mul_le_mul (exposure_mono F t) (by rw [bound_succ]; omega)), ?_⟩
        simp [advanceFrom, hadv, Table.advance, hj]
      · have hgt : 1 < g := by omega
        refine ⟨0, by omega, {q with value := q.value + n * v}, E.anchor_step t s.cursor q g n hj hP hgt, ?_, rfl⟩
        exact hc.trans_le (Nat.mul_le_mul_right _ (exposure_step F _ _ hp.mem_prefixes hj hgt))

theorem mem_mergeAdjacent {e f : Entry} {xs : List Entry} (h : e ∈ mergeAdjacent f xs) :
    ∃ g ∈ f :: xs, e.1 = g.1 := by
  induction xs generalizing f with
  | nil =>
    exact ⟨f, List.mem_cons_self, congrArg Prod.fst (List.mem_singleton.mp h)⟩
  | cons x xs ih =>
    unfold mergeAdjacent at h
    split at h
    · obtain ⟨g, hg, hEq⟩ := ih h
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨x, List.mem_cons_of_mem _ List.mem_cons_self, hEq⟩
      · exact ⟨g, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg), hEq⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨e, List.mem_cons_self, rfl⟩
      · obtain ⟨g, hg, hEq⟩ := ih h
        exact ⟨g, List.mem_cons_of_mem _ hg, hEq⟩

theorem mem_merge {e : Entry} {xs : List Entry} (h : e ∈ merge xs) :
    ∃ f ∈ xs, e.1 = f.1 := by
  unfold merge at h
  cases hs : List.mergeSort xs entryLE with
  | nil => simp [hs] at h
  | cons x ys =>
    rw [hs] at h
    obtain ⟨g, hg, he⟩ := mem_mergeAdjacent h
    have hg' : g ∈ xs.mergeSort entryLE := by rw [hs]; exact hg
    exact ⟨g, (List.mergeSort_perm xs entryLE).mem_iff.mp hg', he⟩

theorem mem_merge_state (s : State) (xs : List Entry) :
    s ∈ (merge xs).map Prod.fst ↔ s ∈ xs.map Prod.fst := by
  have adjacent (e : Entry) (ys : List Entry) :
      s ∈ (mergeAdjacent e ys).map Prod.fst ↔ s ∈ (e :: ys).map Prod.fst := by
    induction ys generalizing e with
    | nil => rfl
    | cons f fs ih =>
      by_cases h : e.1 = f.1 <;> simp [mergeAdjacent, h, ih]
  have h := ((List.mergeSort_perm xs entryLE).map Prod.fst).mem_iff (a := s)
  unfold merge
  cases hs : xs.mergeSort entryLE with
  | nil => simpa [hs] using h
  | cons e ys => exact (adjacent e ys).trans (by simpa [hs] using h)

theorem frontier_good (F : Table) (E : Envelope F) (byTime : Bool) (L U T A B t : ℕ)
    {e : Entry} (he : e ∈ frontier F byTime L U T A B t) :
    Good F E L U A B t e.1 := by
  induction t generalizing e with
  | zero => exact initialized_good F E L U A B he
  | succ t ih =>
    obtain ⟨x, hx, heq⟩ := mem_merge he
    rw [heq]
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    cases hv : T - t with
    | zero =>
      simp only [hv, forward] at hx
      simp at hx
    | succ rem => exact forward_good F E byTime L U A B t rem f.1 f.2 (ih hf) (hv ▸ hx)

def cutSpace (F : Table) (E : Envelope F) (L U A B t : ℕ) : Finset ℕ :=
  (targets L U A B).biUnion fun z =>
    (E.scales t).biUnion fun k =>
      (Finset.range (t * F.maxOffset + 2)).image fun r => cut (F.modulus * k) 0 z - r

theorem targets_card (L U A B : ℕ) : (targets L U A B).card ≤ 4 := by
  unfold targets
  calc
    _ ≤ ({U + 1, A, B + 1} : Finset ℕ).card + 1 := Finset.card_insert_le ..
    _ ≤ (({A, B + 1} : Finset ℕ).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le ..) _
    _ ≤ 4 := by
      have h := Finset.card_insert_le A ({B + 1} : Finset ℕ)
      simp only [Finset.card_singleton] at h
      omega

theorem cutSpace_card (F : Table) (E : Envelope F) (L U A B t : ℕ) :
    (cutSpace F E L U A B t).card ≤ 4 * (E.scales t).card * (t * F.maxOffset + 2) := by
  unfold cutSpace
  rw [Nat.mul_assoc]
  refine (Finset.card_biUnion_le_card_mul _ _ _ ?_).trans
    (Nat.mul_le_mul_right _ (targets_card L U A B))
  intro z hz
  refine Finset.card_biUnion_le_card_mul _ _ _ fun k hk => ?_
  exact Finset.card_image_le.trans_eq (Finset.card_range _)

theorem allowed_mem_cutSpace (F : Table) (E : Envelope F) {L U A B t h : ℕ}
    (H : AllowedCut F E L U A B t h) : h ∈ cutSpace F E L U A B t := by
  obtain ⟨z, hz, k, hk, hk', c, hc, rfl⟩ := H
  let a := F.modulus * k
  have ha : 0 < a := Nat.mul_pos F.modulus_pos hk'
  let y := cut a c z
  let center := cut a 0 z
  let r := center - y
  have h₁ : y ≤ center := by
    apply (cut_le_iff ha c z center).mpr
    have H := (cut_le_iff ha 0 z center).mp le_rfl
    omega
  have hc' : c ≤ a * (1 + t * F.maxOffset) := by
    apply hc.le.trans
    have H := Nat.mul_le_mul_left (t * F.maxOffset) (Nat.succ_le_of_lt F.modulus_pos)
    unfold a bound
    rw [Nat.mul_comm F.modulus k, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm F.modulus (t * F.maxOffset)]
    simpa using Nat.add_le_add_left H F.modulus
  have h₂ : center ≤ y + (1 + t * F.maxOffset) := by
    apply (cut_le_iff ha 0 z _).mpr
    rw [Nat.mul_add, Nat.add_zero]
    exact ((cut_le_iff ha c z y).mp le_rfl).trans (Nat.add_le_add_left hc' _)
  refine Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_biUnion.mpr
    ⟨k, hk, Finset.mem_image.mpr ⟨r, ?_, ?_⟩⟩⟩
  · exact Finset.mem_range.mpr (by dsimp [r]; omega)
  · change center - r = y
    dsimp [r]
    omega

theorem state_count_envelope (F : Table) (E : Envelope F) (byTime : Bool) (L U T A B t : ℕ) :
    (stateKeys F byTime L U T A B t).card ≤
      (t + 1) * (E.periods t).card * (E.anchors t).card * (F.exposureLimit t * bound F t) *
        (4 * (E.scales t).card * (t * F.maxOffset + 2)) ^ 2 := by
  let cuts := cutSpace F E L U A B t
  let keys := (Finset.range (t + 1)) ×ˢ (E.periods t) ×ˢ (E.anchors t) ×ˢ
    (Finset.range (F.exposureLimit t * bound F t)) ×ˢ (cuts ×ˢ cuts)
  let decode (k : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Option State :=
    if hp : 0 < k.2.2.1 then
      (advanceFrom F ⟨k.2.2.1, k.2.2.2.1, hp⟩ k.1).map fun p =>
        ⟨p, k.2.1, ⟨k.2.2.2.2.1, k.2.2.2.2.2⟩⟩
    else none
  have hh : (stateKeys F byTime L U T A B t).card ≤ (keys.image decode).card := by
    apply Finset.card_le_card_of_injOn some
    · intro s hs
      simp only [Finset.mem_coe, stateKeys, List.mem_toFinset, List.mem_map] at hs
      obtain ⟨entry, hmem, rfl⟩ := hs
      obtain ⟨hQ, _, _, hl, hu, _, age, hage, root, hroot, hc, hadv⟩ :=
        frontier_good F E byTime L U T A B t hmem
      apply Finset.mem_image.mpr
      refine ⟨(age, entry.1.period, root.numerator, root.value, entry.1.interval.lo,
        entry.1.interval.hi), ?_, ?_⟩
      · simpa [keys, cuts, Nat.lt_succ_iff] using
          And.intro hage (And.intro hQ (And.intro hroot (And.intro hc
            (And.intro (allowed_mem_cutSpace F E hl) (allowed_mem_cutSpace F E hu)))))
      · simp [decode, root.positive, hadv]
    · intro x _ y _ h
      exact Option.some.inj h
  refine hh.trans (Finset.card_image_le.trans ?_)
  have hc : cuts.card ≤ 4 * (E.scales t).card * (t * F.maxOffset + 2) :=
    cutSpace_card F E L U A B t
  have H := Nat.mul_le_mul_left ((t + 1) * (E.periods t).card * (E.anchors t).card *
    (F.exposureLimit t * bound F t)) (Nat.mul_le_mul hc hc)
  simpa only [keys, Finset.card_product, Finset.card_range, pow_two, Nat.mul_assoc] using H

theorem alphabet_pos (F : Table) : 0 < F.alphabet := by
  unfold Table.alphabet
  apply Nat.mul_pos F.modulus_pos
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  cases F.rows r with
  | live a c ha => exact ha.ne'
  | halt => simp [Row.coefficient]
  | constant => simp [Row.coefficient]

theorem modulus_dvd_alphabet (F : Table) : F.modulus ∣ F.alphabet :=
  Nat.dvd_mul_right ..

theorem coefficient_dvd_alphabet (F : Table) (x : ℕ) :
    (F.row x).coefficient ∣ F.alphabet := by
  exact (Finset.dvd_prod_of_mem (fun r => (F.rows r).coefficient)
    (Finset.mem_univ ⟨x % F.modulus, Nat.mod_lt _ F.modulus_pos⟩)).trans (Nat.dvd_mul_left ..)

def divisorEnvelope (F : Table) : Envelope F where
  periods t := (F.alphabet ^ t).divisors
  numerators t := (F.alphabet ^ t).divisors
  scales t := (F.alphabet ^ t).divisors
  anchors t := (F.alphabet ^ t).divisors
  initial := by simp
  numerator_scale _ _ h := h
  period_step t p q g n Q hj _ hQ := by
    simp only [Nat.mem_divisors] at hQ ⊢
    rw [pow_succ]
    exact ⟨Nat.mul_dvd_mul hQ.1 ((live_factors F p hj).1.trans (modulus_dvd_alphabet F)),
      (Nat.mul_pos (pow_pos (alphabet_pos F) _) (alphabet_pos F)).ne'⟩
  numerator_step t p q g n hj hP := by
    simp only [Nat.mem_divisors] at hP ⊢
    obtain ⟨a, c, ha, hr, hn, _, _, _⟩ := live_data F p hj
    have hA : a ∣ F.alphabet := by
      simpa [hr, Row.coefficient] using coefficient_dvd_alphabet F p.value
    rw [pow_succ]
    refine ⟨(live_factors F p hj).2.1.trans ?_,
      (Nat.mul_pos (pow_pos (alphabet_pos F) _) (alphabet_pos F)).ne'⟩
    rw [hn, Nat.mul_comm a]
    exact Nat.mul_dvd_mul hP.1 hA
  scale_step t p q g n k hj _ hk := by
    simp only [Nat.mem_divisors] at hk ⊢
    rw [pow_succ]
    exact ⟨Nat.mul_dvd_mul hk.1 ((live_factors F p hj).1.trans (modulus_dvd_alphabet F)),
      (Nat.mul_pos (pow_pos (alphabet_pos F) _) (alphabet_pos F)).ne'⟩
  anchor_step t p q g n hj hP _ := by
    simp only [Nat.mem_divisors] at hP ⊢
    obtain ⟨a, c, ha, hr, hn, _, _, _⟩ := live_data F p hj
    have hA : a ∣ F.alphabet := by
      simpa [hr, Row.coefficient] using coefficient_dvd_alphabet F p.value
    rw [pow_succ]
    refine ⟨(live_factors F p hj).2.1.trans ?_,
      (Nat.mul_pos (pow_pos (alphabet_pos F) _) (alphabet_pos F)).ne'⟩
    rw [hn, Nat.mul_comm a]
    exact Nat.mul_dvd_mul hP.1 hA
  anchor_mono t k hk := by
    simp only [Nat.mem_divisors] at hk ⊢
    rw [pow_succ]
    exact ⟨hk.1.trans (Nat.dvd_mul_right ..),
      (Nat.mul_pos (pow_pos (alphabet_pos F) _) (alphabet_pos F)).ne'⟩

theorem divisor_card_bound (F : Table) (t : ℕ) :
    (F.alphabet ^ t).divisors.card ≤ scaleLimit F t := by
  cases t with
  | zero => simp [scaleLimit]
  | succ t =>
    have hp : F.alphabet ^ (t + 1) ≠ 0 := (pow_pos (alphabet_pos F) _).ne'
    rw [Nat.divisors_eq_image_Iic_factorization_prod_pow hp]
    refine Finset.card_image_le.trans ?_
    rw [Finsupp.card_Iic]
    change (∏ p ∈ (F.alphabet ^ (t + 1)).primeFactors,
      (Finset.Iic ((F.alphabet ^ (t + 1)).factorization p)).card) ≤ _
    rw [Nat.primeFactors_pow_succ, scaleLimit, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p _
    simp only [Nat.card_Iic, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.factorization_lt p (alphabet_pos F).ne').le) _

theorem state_count (F : Table) (byTime : Bool) (L U T A B t : ℕ) :
    (stateKeys F byTime L U T A B t).card ≤ stateLimit F t := by
  refine (state_count_envelope F (divisorEnvelope F) byTime L U T A B t).trans ?_
  unfold stateLimit divisorEnvelope
  have h := divisor_card_bound F t
  simp only [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at *
  gcongr

end Unified
