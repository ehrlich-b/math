module

public import Unified.Model
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace Unified

theorem cut_le_iff {a : ℕ} (ha : 0 < a) (c z h : ℕ) :
    cut a c z ≤ h ↔ z ≤ a * h + c := by
  unfold cut
  rw [show (z - c + (a - 1)) / a ≤ h ↔ (z - c + (a - 1)) / a < h + 1 by omega,
    Nat.div_lt_iff_lt_mul ha, Nat.mul_comm (h + 1), Nat.mul_succ]
  omega

theorem cut_lt_iff {a : ℕ} (ha : 0 < a) (c z h : ℕ) :
    h < cut a c z ↔ a * h + c < z := by
  simpa only [not_le] using not_congr (cut_le_iff ha c z h)

def population (I : Interval) (ok : ℕ → Bool) : ℕ :=
  ((Finset.Ico I.lo I.hi).filter fun h => ok h = true).card

@[simp] theorem population_true (I : Interval) : population I (fun _ => true) = I.width := by
  simp [population, Interval.width]

@[simp] theorem population_false (I : Interval) : population I (fun _ => false) = 0 := by
  simp [population]

theorem population_empty {I : Interval} (h : ¬ I.lo < I.hi) (ok : ℕ → Bool) :
    population I ok = 0 := by
  have H : Finset.Ico I.lo I.hi = ∅ := by
    ext x
    simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]
    omega
  simp [population, H]

theorem population_congr (I : Interval) (ok other : ℕ → Bool)
    (H : ∀ x, I.lo ≤ x → x < I.hi → ok x = other x) :
    population I ok = population I other := by
  unfold population
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor <;> rintro ⟨hx, hh⟩ <;> exact ⟨hx, by simpa [H x hx.1 hx.2] using hh⟩

theorem sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem population_pull (I : Interval) (ok : ℕ → Bool) (a : ℕ) (ha : 0 < a) :
    population I ok =
      ((List.range a).map fun r => population (I.pull a r) (fun h => ok (a * h + r))).sum := by
  rw [sum_range]
  let S := (Finset.Ico I.lo I.hi).filter fun h => ok h = true
  change S.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => x % a)
    (t := Finset.range a) (fun x _ => Finset.mem_range.mpr (Nat.mod_lt x ha))]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.mem_range.mp hr
  unfold population
  apply Finset.card_bij (fun x _ => x / a)
  · intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    obtain ⟨⟨⟨hl, hu⟩, hk⟩, hm⟩ := hx
    have he : a * (x / a) + r = x := by have := Nat.mod_add_div x a; omega
    exact ⟨⟨(cut_le_iff ha ..).mpr (by simpa [he] using hl),
      (cut_lt_iff ha ..).mpr (by simpa [he] using hu)⟩, by simpa [he] using hk⟩
  · intro x hx y hy hxy
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx hy
    have hx' := Nat.mod_add_div x a
    have hy' := Nat.mod_add_div y a
    simp only [hxy, hx.2, hy.2] at hx' hy'
    omega
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_Ico, Interval.pull] at hh
    refine ⟨a * h + r, ?_, Nat.mul_add_div ha h r |>.trans ?_⟩
    · have hl := (cut_le_iff ha ..).mp hh.1.1
      have hu := (cut_lt_iff ha ..).mp hh.1.2
      simp [S, hl, hu, hh.2, Nat.mod_eq_of_lt hr']
    · simp [Nat.div_eq_of_lt hr']

theorem overlap_width (I J : Interval) :
    (I.overlap J).width = population I (fun h => decide (J.lo ≤ h ∧ h < J.hi)) := by
  rw [← population_true]
  unfold population
  congr 1
  ext h
  simp [Interval.overlap, and_assoc, and_left_comm]

theorem population_remove (I J : Interval) (ok : ℕ → Bool) :
    ((I.remove J).map fun K => population K ok).sum =
      population I (fun h => decide (¬ (J.lo ≤ h ∧ h < J.hi)) && ok h) := by
  unfold Interval.remove
  split
  next hJ =>
    let P := (Finset.Ico I.lo I.hi).filter (fun h => ok h = true)
    have hlo : (Finset.Ico I.lo (min I.hi J.lo)).filter (fun h => ok h = true) =
        P.filter (fun h => h < J.lo) := by
      ext h
      simp only [P, Finset.mem_filter, Finset.mem_Ico, lt_min_iff]
      tauto
    have hhi : (Finset.Ico (max I.lo J.hi) I.hi).filter (fun h => ok h = true) =
        P.filter (fun h => J.hi ≤ h) := by
      ext h
      simp only [P, Finset.mem_filter, Finset.mem_Ico, max_le_iff]
      tauto
    have hdis : Disjoint (P.filter (· < J.lo)) (P.filter (J.hi ≤ ·)) := by
      simp only [Finset.disjoint_left, Finset.mem_filter]
      omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, population,
      hlo, hhi, ← Finset.card_union_of_disjoint hdis]
    congr 1
    ext h
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases hOk : ok h = true <;> simp [hOk]
    all_goals omega
  next hJ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    apply population_congr
    intro h _ _
    have : ¬ (J.lo ≤ h ∧ h < J.hi) := by omega
    simp [this]

theorem population_credit (I J : Interval) (ok : ℕ → Bool) :
    (I.overlap J).width + ((I.remove J).map fun K => population K ok).sum =
      population I (fun h => decide (J.lo ≤ h ∧ h < J.hi) || ok h) := by
  rw [overlap_width, population_remove]
  unfold population
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext h
    by_cases hp : J.lo ≤ h ∧ h < J.hi <;> simp [hp]
    · omega
  · apply Finset.disjoint_left.mpr
    intro h hh hn
    simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hh hn
    exact hn.2.1 hh.2

theorem Cursor.scale_pos (F : Table) (p : Cursor) : 0 < p.scale F :=
  Nat.mul_pos F.modulus_pos p.positive

theorem row_eval (F : Table) (p : Cursor) (h : ℕ) :
    F.row (p.eval F h) = F.row p.value := by
  unfold Table.row Cursor.eval Cursor.scale
  apply congrArg F.rows
  apply Fin.ext
  simp [Nat.mul_assoc]

theorem eval_div (F : Table) (p : Cursor) (h : ℕ) :
    p.eval F h / F.modulus = p.numerator * h + p.value / F.modulus := by
  unfold Cursor.eval Cursor.scale
  rw [Nat.mul_assoc, Nat.mul_add_div F.modulus_pos]

theorem jump_step (F : Table) (p : Cursor) (h : ℕ) :
    F.step (p.eval F h) =
      match F.jump p with
      | .halt => none
      | .constant c => some c
      | .live _ a q => some (a * h + q.value) := by
  unfold Table.step Table.jump
  rw [row_eval, eval_div]
  cases F.row p.value <;> simp
  ring

theorem live_data (F : Table) (p : Cursor) {g n : ℕ} {q : Cursor}
    (H : F.jump p = .live g n q) :
    ∃ a c ha, F.row p.value = .live a c ha ∧ n = a * p.numerator ∧
      g = F.modulus / n.gcd F.modulus ∧ q.numerator = n / n.gcd F.modulus ∧
      q.value = a * (p.value / F.modulus) + c := by
  unfold Table.jump at H
  split at H
  next => contradiction
  next => contradiction
  next a c ha hr =>
    injection H with h₁ h₂ h₃
    subst g n q
    exact ⟨a, c, ha, hr, rfl, rfl, rfl, rfl⟩

theorem live_factors (F : Table) (p : Cursor) {g n : ℕ} {q : Cursor}
    (H : F.jump p = .live g n q) :
    g ∣ F.modulus ∧ q.numerator ∣ n ∧ F.modulus * q.numerator = n * g := by
  obtain ⟨a, c, ha, hr, hn, hg, hq, hc⟩ := live_data F p H
  have hd₁ := Nat.gcd_dvd_left n F.modulus
  have hd₂ := Nat.gcd_dvd_right n F.modulus
  refine ⟨hg ▸ Nat.div_dvd_of_dvd hd₂, hq ▸ Nat.div_dvd_of_dvd hd₁, ?_⟩
  rw [hg, hq]
  generalize n.gcd F.modulus = d at hd₁ hd₂ ⊢
  calc
    _ = (F.modulus / d * d) * (n / d) := by rw [Nat.div_mul_cancel hd₂]
    _ = (n / d * d) * (F.modulus / d) := by ring
    _ = _ := by rw [Nat.div_mul_cancel hd₁]

/-- The seed representative and row history erased by the executable merge.
Coefficients are listed newest first and determine the positive row slopes. -/
inductive LivePrefix (F : Table) : ℕ → Cursor → ℕ → ℕ → List ℕ → Prop where
  | initial (r : ℕ) (hr : r < F.modulus) : LivePrefix F 0 ⟨1, r, by decide⟩ 1 r []
  | step {t Q u : ℕ} {p : Cursor} {coefficients : List ℕ}
      (previous : LivePrefix F t p Q u coefficients)
      {g n : ℕ} {q : Cursor} (jump : F.jump p = .live g n q)
      {v : ℕ} (digit : v < g) :
      LivePrefix F (t + 1) {q with value := q.value + n * v} (Q * g)
        (u + F.modulus * Q * v) ((F.row p.value).coefficient :: coefficients)

theorem LivePrefix.mem_prefixes {F : Table} {t Q u coefficients p}
    (h : LivePrefix F t p Q u coefficients) : p ∈ F.prefixes t := by
  induction h with
  | initial r hr => exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩
  | step _ hj hv ih =>
    rw [Table.prefixes]
    refine List.mem_flatMap.mpr ⟨_, ih, ?_⟩
    rw [hj]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr hv, rfl⟩

theorem LivePrefix.length {F : Table} {t Q u coefficients p}
    (h : LivePrefix F t p Q u coefficients) : coefficients.length = t := by
  induction h with
  | initial => rfl
  | step _ _ _ ih => simp [ih]

def score (F : Table) (byTime : Bool) (A B t : ℕ) (s : State) : ℕ :=
  population s.interval fun h => accepted F byTime A B t (s.cursor.eval F h)

def total (f : State → ℕ) (xs : List Entry) : ℕ :=
  (xs.map fun (s, w) => w * f s).sum

@[simp] theorem total_nil (f : State → ℕ) : total f [] = 0 := rfl

@[simp] theorem total_cons (f : State → ℕ) (e : Entry) (xs : List Entry) :
    total f (e :: xs) = e.2 * f e.1 + total f xs := rfl

theorem total_append (f : State → ℕ) (xs ys : List Entry) :
    total f (xs ++ ys) = total f xs + total f ys := by
  simp [total, List.sum_append]

theorem total_flatMap (f : State → ℕ) (xs : List α) (g : α → List Entry) :
    total f (xs.flatMap g) = (xs.map fun x => total f (g x)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total_append, ih]

theorem total_perm (f : State → ℕ) {xs ys : List Entry} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem total_mergeAdjacent (f : State → ℕ) (e : Entry) (xs : List Entry) :
    total f (mergeAdjacent e xs) = total f (e :: xs) := by
  induction xs generalizing e with
  | nil => rfl
  | cons x xs ih =>
    unfold mergeAdjacent
    split
    next h => simp [ih, h, Nat.add_mul, Nat.add_assoc]
    next => simp [ih]

@[simp] theorem total_merge (f : State → ℕ) (xs : List Entry) :
    total f (merge xs) = total f xs := by
  have h := total_perm f (List.mergeSort_perm xs entryLE)
  unfold merge
  cases hs : List.mergeSort xs entryLE with
  | nil => simpa only [hs] using h
  | cons e es => rw [total_mergeAdjacent]; simpa only [hs] using h

@[simp] theorem score_packet (F : Table) (byTime : Bool) (A B t : ℕ) (s : State) (w : ℕ) :
    total (score F byTime A B t) (packet s w) = w * score F byTime A B t s := by
  unfold packet
  split
  · simp
  next h =>
    have H : score F byTime A B t s = 0 := population_empty h _
    simp [H]

theorem eval_window (F : Table) (p : Cursor) (A B h : ℕ) :
    inWindow A B (p.eval F h) =
      decide (cut (p.scale F) p.value A ≤ h ∧ h < cut (p.scale F) p.value (B + 1)) := by
  unfold inWindow
  rw [decide_eq_decide]
  simp [cut_le_iff (p.scale_pos F), cut_lt_iff (p.scale_pos F), Cursor.eval]

theorem credit_step (F : Table) (byTime : Bool) (A B t : ℕ) (I : Interval) (p : Cursor) :
    let J := (⟨A, B + 1⟩ : Interval).pull (p.scale F) p.value
    let hits := if byTime then (I.overlap J).width else 0
    let survivors := if byTime then I.remove J else [I]
    population I (fun h => accepted F byTime A B (t + 1) (p.eval F h)) =
      hits + (survivors.map fun K =>
        population K fun h => (F.step (p.eval F h)).any (accepted F byTime A B t)).sum := by
  cases byTime with
  | false => simp [accepted]
  | true =>
    simp only [ite_true, accepted, Bool.true_and]
    rw [population_credit]
    apply population_congr
    intro h _ _
    rw [eval_window]
    rfl

theorem score_at_end (F : Table) (byTime : Bool) (A B : ℕ) (s : State) (w : ℕ) :
    (forward F byTime A B 0 s w).1 = w * score F byTime A B 0 s := by
  simp only [forward, score, ite_true, overlap_width]
  congr 1
  apply population_congr
  intro x _ _
  exact (eval_window F s.cursor A B x).symm

theorem sum_weight (w : ℕ) (xs : List α) (f : α → ℕ) :
    (xs.map fun x => w * f x).sum = w * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem score_forward (F : Table) (byTime : Bool) (A B t : ℕ) (s : State) (w : ℕ) :
    let out := forward F byTime A B (t + 1) s w
    out.1 + total (score F byTime A B t) out.2 = w * score F byTime A B (t + 1) s := by
  dsimp only
  simp only [forward, score, Nat.succ_ne_zero, ite_false]
  rw [credit_step]
  simp only [jump_step]
  cases hj : F.jump s.cursor with
  | halt => simp
  | constant c =>
    cases hc : accepted F byTime A B t c <;> simp [hc]
  | live g a q =>
    have hf := live_factors F s.cursor hj
    have hg := Nat.pos_of_dvd_of_pos hf.1 F.modulus_pos
    simp only [Option.any_some, Nat.mul_add, total_flatMap, score_packet]
    congr 1
    rw [← sum_weight]
    apply congrArg List.sum
    apply List.map_congr_left
    intro I _
    rw [population_pull I _ g hg, ← sum_weight]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v _
    congr 1
    apply population_congr
    intro h _ _
    congr 1
    simp only [Cursor.eval, Cursor.scale]
    rw [hf.2.2]
    ring

theorem sum_forward (F : Table) (byTime : Bool) (A B t : ℕ) (xs : List Entry) :
    let out := layer F byTime A B (t + 1) xs
    out.1 + total (score F byTime A B t) out.2 =
      total (score F byTime A B (t + 1)) xs := by
  unfold layer
  simp only [total_merge]
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have he := score_forward F byTime A B t e.1 e.2
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, total_append, total_cons] at *
    omega

theorem countFrom_eq (F : Table) (byTime : Bool) (A B t : ℕ) (xs : List Entry) :
    countFrom F byTime A B t xs = total (score F byTime A B t) xs := by
  induction t generalizing xs with
  | zero =>
    simp only [countFrom, layer]
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      simp only [List.map_cons, List.sum_cons, total_cons, score_at_end, ih]
  | succ t ih =>
    change (layer F byTime A B (t + 1) xs).1 +
      countFrom F byTime A B t (layer F byTime A B (t + 1) xs).2 = _
    rw [ih]
    exact sum_forward F byTime A B t xs

theorem countFrom_initialize (F : Table) (byTime : Bool) (L U T A B : ℕ) :
    countFrom F byTime A B T (initialEntries F L U) =
      ((Finset.Icc L U).filter fun x => accepted F byTime A B T x = true).card := by
  rw [countFrom_eq]
  unfold initialEntries
  simp only [total_flatMap, score_packet, Nat.one_mul, score,
    Cursor.eval, Cursor.scale, Nat.mul_one]
  rw [← population_pull _ _ _ F.modulus_pos]
  unfold population
  congr 1

theorem accepted_exact (F : Table) (A B t x : ℕ) :
    accepted F false A B t x = true ↔ ∃ z, OrbitValue F x t z ∧ A ≤ z ∧ z ≤ B := by
  induction t generalizing x with
  | zero => simp [accepted, inWindow, OrbitValue, Table.orbit]
  | succ t ih =>
    cases hs : F.step x with
    | none => simp [accepted, OrbitValue, Table.orbit, hs]
    | some y => simp [accepted, OrbitValue, Table.orbit, hs, ih, OrbitValue]

theorem accepted_exists (F : Table) (A B t x : ℕ) :
    accepted F true A B t x = true ↔ ∃ k ≤ t, ReachesAt F x k A B := by
  induction t generalizing x with
  | zero => simp [ReachesAt, accepted, inWindow, OrbitValue, Table.orbit]
  | succ t ih =>
    simp only [accepted, Bool.true_and, Bool.or_eq_true, inWindow, decide_eq_true_eq, ReachesAt]
    constructor
    · rintro (hh | hh)
      · exact ⟨0, by omega, x, rfl, hh⟩
      · cases hs : F.step x with
        | none => simp [hs] at hh
        | some y =>
          simp only [hs, Option.any_some] at hh
          obtain ⟨k, hk, z, hz, hw⟩ := (ih y).mp hh
          exact ⟨k + 1, by omega, z, by simpa [OrbitValue, Table.orbit, hs] using hz, hw⟩
    · rintro ⟨k, hk, z, hz, hw⟩
      cases k with
      | zero =>
        left
        have : x = z := Option.some.inj hz
        simpa [this] using hw
      | succ k =>
        right
        cases hs : F.step x with
        | none => simp [OrbitValue, Table.orbit, hs] at hz
        | some y =>
          simp only [Option.any_some]
          exact (ih y).mpr ⟨k, by omega, z, by simpa [OrbitValue, Table.orbit, hs] using hz, hw⟩

theorem accepted_byTime (F : Table) (A B t x : ℕ) :
    accepted F true A B t x = true ↔ HitsBy F x t A B := by
  classical
  rw [accepted_exists]
  constructor
  · rintro ⟨k, hk, hv⟩
    have H : ∃ j, ReachesAt F x j A B := ⟨k, hv⟩
    exact ⟨Nat.find H, (Nat.find_min' H hv).trans hk, Nat.find_spec H, fun _ => Nat.find_min H⟩
  · rintro ⟨k, hk, hv, _⟩
    exact ⟨k, hk, hv⟩

open Function in
theorem orbit_iterate (F : Table) (T : ℕ) (x : Option ℕ) :
    (fun o : Option ℕ => o.bind F.step)^[T] x = x.bind (F.orbit T) := by
  induction T generalizing x with
  | zero => cases x <;> rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply, ih]
    cases x <;> rfl

open Function in
open scoped Classical in
theorem exact_correct (F : Table) (L U T A B : ℕ) :
    exactCount F L U T A B =
      ((Finset.Icc L U).filter fun x => ReachesAt F x T A B).card := by
  classical
  rw [exactCount, countFrom_initialize]
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun _ => accepted_exact F A B T x

open scoped Classical in
theorem byTime_correct (F : Table) (L U T A B : ℕ) :
    byTimeCount F L U T A B =
      ((Finset.Icc L U).filter fun x => HitsBy F x T A B).card := by
  classical
  rw [byTimeCount, countFrom_initialize]
  congr 1
  ext x
  simp [accepted_byTime]

end Unified
