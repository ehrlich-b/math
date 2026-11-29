module

public import OneBase.Bounds
public import Unified.Classes
meta import OneBase.Bounds
meta import Unified.Classes

@[expose] public section

namespace Unified.LandedOneBase

theorem base_pos (F : OneBase.Table) : 0 < F.base :=
  Nat.zero_lt_of_lt F.base_ge

theorem quotient_pos (F : OneBase.Table) (k : ℕ) (h : F.base ^ k ∣ F.modulus) :
    0 < F.modulus / F.base ^ k :=
  Nat.div_pos (Nat.le_of_dvd F.modulus_pos h) (pow_pos (base_pos F) _)

def rowAt (F : OneBase.Table) (r : Fin F.modulus) : Row :=
  match h : F.rows r with
  | .halt => .halt
  | .constant c => .constant c
  | .expand k c => .live (F.modulus * F.base ^ k) c
      (Nat.mul_pos F.modulus_pos (pow_pos (base_pos F) _))
  | .contract k c => .live (F.modulus / F.base ^ k) c
      (quotient_pos F k (F.integral r k c h))

private theorem rowAt_halt (F : OneBase.Table) (r) (h : F.rows r = .halt) :
    rowAt F r = .halt := by unfold rowAt; split <;> simp_all

private theorem rowAt_constant (F : OneBase.Table) (r c) (h : F.rows r = .constant c) :
    rowAt F r = .constant c := by unfold rowAt; split <;> simp_all

private theorem rowAt_expand (F : OneBase.Table) (r k c) (h : F.rows r = .expand k c) :
    rowAt F r = .live (F.modulus * F.base ^ k) c
      (Nat.mul_pos F.modulus_pos (pow_pos (base_pos F) _)) := by
  unfold rowAt
  split <;> simp_all

private theorem rowAt_contract (F : OneBase.Table) (r k c) (h : F.rows r = .contract k c) :
    rowAt F r = .live (F.modulus / F.base ^ k) c
      (quotient_pos F k (F.integral r k c h)) := by
  unfold rowAt
  split
  · simp_all
  · simp_all
  · simp_all
  · rename_i k' c' hr
    obtain ⟨rfl, rfl⟩ := OneBase.Row.contract.inj (hr.symm.trans h)
    rfl

def table (F : OneBase.Table) : Table := ⟨F.modulus, F.modulus_pos, rowAt F⟩

theorem oneBase (F : OneBase.Table) : OneBase (table F) F.base F.maxExponent := by
  intro r a c ha h
  have hK : (F.rows r).magnitude ≤ F.maxExponent :=
    Finset.le_sup (f := fun r => (F.rows r).magnitude) (Finset.mem_univ _)
  change rowAt F r = _ at h
  unfold rowAt at h
  split at h
  · contradiction
  · contradiction
  · next k d hr =>
      cases h
      exact ⟨k, by simpa [hr, OneBase.Row.magnitude] using hK, Or.inl rfl⟩
  · next k d hr =>
      have hd := F.integral r k d hr
      cases h
      exact ⟨k, by simpa [hr, OneBase.Row.magnitude] using hK, Or.inr (Nat.div_mul_cancel hd)⟩

@[simp] theorem maxOffset (F : OneBase.Table) : (table F).maxOffset = F.maxOffset := by
  unfold Table.maxOffset OneBase.Table.maxOffset
  congr 1
  funext r
  change (rowAt F r).offset = (F.rows r).offset
  unfold rowAt
  split <;> simp_all [Row.offset, OneBase.Row.offset]

@[simp] theorem step (F : OneBase.Table) (x : ℕ) : (table F).step x = F.step x := by
  unfold Table.step OneBase.Table.step Table.row OneBase.Table.row
  change (match rowAt F ⟨x % F.modulus, Nat.mod_lt _ F.modulus_pos⟩ with
    | .halt => none
    | .constant c => some c
    | .live a c _ => some (a * (x / F.modulus) + c)) = _
  cases h : F.rows ⟨x % F.modulus, Nat.mod_lt _ F.modulus_pos⟩ with
  | halt => rw [rowAt_halt F _ h]
  | constant c => rw [rowAt_constant F _ _ h]
  | expand k c => rw [rowAt_expand F _ _ _ h]
  | contract k c => rw [rowAt_contract F _ _ _ h]

@[simp] theorem orbit (F : OneBase.Table) (t x : ℕ) : (table F).orbit t x = F.orbit t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp [Table.orbit, OneBase.Table.orbit, ih]

def cursor (F : OneBase.Table) (p : OneBase.Cursor) : Cursor :=
  ⟨F.base ^ p.exponent, p.value, pow_pos (base_pos F) _⟩

theorem jump (F : OneBase.Table) (p : OneBase.Cursor) :
    (table F).jump (cursor F p) =
      match F.jump p with
      | .halt => .halt
      | .constant c => .constant c
      | .advance q => .live 1 ((cursor F q).scale (table F)) (cursor F q)
      | .split d a c => .live (F.base ^ d) a ⟨1, c, by decide⟩ := by
  have hr : (table F).row (cursor F p).value =
      rowAt F ⟨p.value % F.modulus, Nat.mod_lt _ F.modulus_pos⟩ := rfl
  unfold Table.jump OneBase.Table.jump OneBase.Table.row
  rw [hr]
  cases h : F.rows ⟨p.value % F.modulus, Nat.mod_lt _ F.modulus_pos⟩ with
  | halt => rw [rowAt_halt F _ h]
  | constant c => rw [rowAt_constant F _ _ h]
  | expand k c =>
    rw [rowAt_expand F _ _ _ h]
    have hn : F.modulus * F.base ^ k * F.base ^ p.exponent =
        F.modulus * F.base ^ (p.exponent + k) := by rw [Nat.add_comm, pow_add, Nat.mul_assoc]
    simp [Nat.div_self F.modulus_pos, hn, Cursor.scale, cursor, table,
      Nat.mul_div_cancel_left _ F.modulus_pos]
  | contract k c =>
    rw [rowAt_contract F _ _ _ h]
    let a := F.modulus / F.base ^ k
    have hdiv := F.integral _ k c h
    have ha : a * F.base ^ k = F.modulus := Nat.div_mul_cancel hdiv
    by_cases hk : k ≤ p.exponent
    · have hn : a * F.base ^ p.exponent = F.modulus * F.base ^ (p.exponent - k) := by
        rw [← ha, Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
      simp [hk, Cursor.scale, cursor, table,
        ← show a = F.modulus / F.base ^ k from rfl, hn,
        Nat.div_self F.modulus_pos, Nat.mul_div_cancel_left _ F.modulus_pos]
    · have hg : (a * F.base ^ p.exponent) * F.base ^ (k - p.exponent) = F.modulus := by
        rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : p.exponent ≤ k), ha]
      have hn : 0 < a * F.base ^ p.exponent :=
        Nat.mul_pos (quotient_pos F k hdiv) (pow_pos (base_pos F) _)
      have hgcd := Nat.gcd_eq_left (show a * F.base ^ p.exponent ∣ F.modulus from ⟨_, hg.symm⟩)
      have hd := Nat.div_eq_of_eq_mul_right hn hg.symm
      have hs : F.modulus / F.base ^ (k - p.exponent) = a * F.base ^ p.exponent :=
        Nat.div_eq_of_eq_mul_left (pow_pos (base_pos F) _) hg.symm
      simp [hk, cursor, table, ← show a = F.modulus / F.base ^ k from rfl,
        hgcd, hd, hs, Nat.div_self hn]

def interval (I : OneBase.Interval) : Interval := ⟨I.lo, I.hi⟩

def project (F : OneBase.Table) (s : OneBase.State) (p : OneBase.Cursor) : State :=
  ⟨cursor F p, F.base ^ s.depth, interval s.interval⟩

@[simp] theorem interval_pull (I : OneBase.Interval) (a c : ℕ) :
    interval (I.pull a c) = (interval I).pull a c := rfl

theorem interval_remove (I J : OneBase.Interval) :
    (I.remove J).map interval = (interval I).remove (interval J) := by
  by_cases h : J.lo < J.hi <;> simp [OneBase.Interval.remove, Interval.remove, interval, h]

theorem pull_one (I : Interval) : I.pull 1 0 = I := by
  cases I
  simp [Interval.pull, cut]

theorem packet_mem {s : OneBase.State} {w : ℕ} {e : OneBase.Entry}
    (h : e ∈ OneBase.packet s w) : e.1 = s ∧ s.interval.lo < s.interval.hi := by
  unfold OneBase.packet at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl, by assumption⟩
  · simp at h

theorem forward_projects (F : OneBase.Table) (byTime : Bool) (A B t : ℕ)
    (s : OneBase.State) (w newWeight : ℕ) {p : OneBase.Cursor}
    (hp : F.cursor s.anchor s.age = some p) {e : OneBase.Entry}
    (he : e ∈ (OneBase.forward F byTime A B t s w).2) :
    ∃ q, F.cursor e.1.anchor e.1.age = some q ∧
      project F e.1 q ∈ ((forward (table F) byTime A B t (project F s p) newWeight).2).map Prod.fst := by
  by_cases ht : t = 0
  · simp [OneBase.forward, hp, ht] at he
  let J := (⟨A, B + 1⟩ : OneBase.Interval).pull (p.scale F) p.value
  let survivors := if byTime then s.interval.remove J else [s.interval]
  have hsurv : survivors.map interval =
      if byTime then (interval s.interval).remove
        ((⟨A, B + 1⟩ : Interval).pull ((cursor F p).scale (table F)) (cursor F p).value)
      else [interval s.interval] := by
    cases byTime
    · rfl
    · simp only [survivors, ↓reduceIte, interval_remove]
      rfl
  have take (g n : ℕ) (q : Cursor) (hj : (table F).jump (cursor F p) = .live g n q)
      (I : OneBase.Interval) (hI : I ∈ survivors) (v : ℕ) (hv : v ∈ List.range g)
      (hne : ((interval I).pull g v).lo < ((interval I).pull g v).hi) :
      (⟨{q with value := q.value + n * v}, F.base ^ s.depth * g, (interval I).pull g v⟩ : State) ∈
        ((forward (table F) byTime A B t (project F s p) newWeight).2).map Prod.fst := by
    simp only [forward, project, if_neg ht, hj, List.mem_map]
    refine ⟨(⟨{q with value := q.value + n * v}, F.base ^ s.depth * g, (interval I).pull g v⟩,
      newWeight), List.mem_flatMap.mpr ⟨interval I, ?_, ?_⟩, rfl⟩
    · rw [← hsurv]
      exact List.mem_map_of_mem hI
    · exact List.mem_flatMap.mpr ⟨v, hv, by simp [packet, hne]⟩
  simp only [OneBase.forward, hp, if_neg ht] at he
  cases hj : F.jump p with
  | halt => simp [hj] at he
  | constant c => simp [hj] at he
  | advance q =>
    simp only [hj] at he
    obtain ⟨I, hI, hpacket⟩ := List.mem_flatMap.mp he
    obtain ⟨heq, hne⟩ := packet_mem hpacket
    rw [heq]
    refine ⟨q, by simp [OneBase.Table.cursor, hp, hj], ?_⟩
    have hj' := jump F p
    rw [hj] at hj'
    simpa [project, pull_one] using
      take 1 _ _ hj' I hI 0 (by decide) (by simpa [pull_one, interval] using hne)
  | split d a c =>
    simp only [hj] at he
    obtain ⟨I, hI, hchildren⟩ := List.mem_flatMap.mp he
    obtain ⟨v, hv, hpacket⟩ := List.mem_flatMap.mp hchildren
    obtain ⟨heq, hne⟩ := packet_mem hpacket
    rw [heq]
    refine ⟨⟨0, a * v + c⟩, rfl, ?_⟩
    have hj' := jump F p
    rw [hj] at hj'
    simpa [project, cursor, pow_add, Nat.add_comm c] using
      take (F.base ^ d) a _ hj' I hI v hv hne

theorem frontier_projects_entry (F : OneBase.Table) (byTime : Bool) (L U T A B t : ℕ)
    {e : OneBase.Entry} (he : e ∈ OneBase.frontier F byTime L U T A B t) :
    ∃ p, F.cursor e.1.anchor e.1.age = some p ∧
      project F e.1 p ∈ (frontier (table F) byTime L U T A B t).map Prod.fst := by
  induction t generalizing e with
  | zero =>
    obtain ⟨r, hr, hpacket⟩ := List.mem_flatMap.mp he
    obtain ⟨heq, hne⟩ := packet_mem hpacket
    rw [heq]
    refine ⟨⟨0, r⟩, rfl, List.mem_map.mpr ⟨(_, 1), ?_, rfl⟩⟩
    apply List.mem_flatMap.mpr
    refine ⟨r, hr, ?_⟩
    have hne' : ((⟨L, U + 1⟩ : Interval).pull F.modulus r).lo <
        ((⟨L, U + 1⟩ : Interval).pull F.modulus r).hi := hne
    simp [cursor, packet, interval, table, hne']
    rfl
  | succ t ih =>
    obtain ⟨e', he', heq⟩ := OneBase.mem_merge he
    obtain ⟨y, hy, he'⟩ := List.mem_flatMap.mp he'
    obtain ⟨src, hsrc, rfl⟩ := List.mem_map.mp hy
    obtain ⟨p, hp, hm⟩ := ih hsrc
    obtain ⟨dst, hdst, hproj⟩ := List.mem_map.mp hm
    obtain ⟨q, hq, hnext⟩ := forward_projects F byTime A B (T - t) src.1 src.2 dst.2 hp he'
    rw [heq]
    refine ⟨q, hq, ?_⟩
    simp only [frontier, layer]
    apply (mem_merge_state _ _).mpr
    obtain ⟨raw, hraw, hkey⟩ := List.mem_map.mp hnext
    refine List.mem_map.mpr ⟨raw, List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hdst, ?_⟩, hkey⟩
    simpa only [hproj] using hraw

/-- Each landed key projects to a unified key in the same layer. The landed
age and anchor may give several keys with the same projection. -/
theorem frontier_projects (F : OneBase.Table) (byTime : Bool) (L U T A B t : ℕ)
    {s : OneBase.State} (hs : s ∈ OneBase.stateKeys F byTime L U T A B t) :
    ∃ p, F.cursor s.anchor s.age = some p ∧
      project F s p ∈ stateKeys (table F) byTime L U T A B t := by
  simp only [OneBase.stateKeys, List.mem_toFinset, List.mem_map] at hs
  obtain ⟨e, he, rfl⟩ := hs
  simpa only [stateKeys, List.mem_toFinset] using frontier_projects_entry F byTime L U T A B t he

/-- Keep the landed age and anchor, and use the general period and cut carriers
for the remaining parts of each landed key. -/
theorem state_count (F : OneBase.Table) (byTime : Bool) (L U T A B t : ℕ) :
    (OneBase.stateKeys F byTime L U T A B t).card ≤ OneBase.stateLimit F t := by
  let E := oneBaseEnvelope (table F) F.base F.maxExponent F.base_ge (oneBase F)
  let cuts := cutSpace (table F) E L U A B t
  let keys := (Finset.range (t + 1)) ×ˢ (E.periods t) ×ˢ (Finset.range (OneBase.bound F t)) ×ˢ
    (cuts ×ˢ cuts)
  have hkeys : (OneBase.stateKeys F byTime L U T A B t).card ≤ keys.card := by
    apply Finset.card_le_card_of_injOn
      (fun s : OneBase.State => (s.age, F.base ^ s.depth, s.anchor, s.interval.lo, s.interval.hi))
    · intro s hs
      obtain ⟨p, hp, hproject⟩ := frontier_projects F byTime L U T A B t hs
      obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hproject)
      have hgood := frontier_good (table F) E byTime L U T A B t he
      rw [heq] at hgood
      obtain ⟨hQ, _, _, hlo, hhi, _⟩ := hgood
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
      obtain ⟨hage, hanchor, _⟩ := OneBase.frontier_good F byTime L U T A B t hold
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hage), Finset.mem_product.mpr
        ⟨hQ, Finset.mem_product.mpr ⟨Finset.mem_range.mpr
          (hanchor.trans_le (OneBase.bound_mono F (Nat.sub_le ..))),
          Finset.mem_product.mpr ⟨allowed_mem_cutSpace (table F) E hlo,
            allowed_mem_cutSpace (table F) E hhi⟩⟩⟩⟩
    · rintro ⟨a, d, c, l, u⟩ _ ⟨a', d', c', l', u'⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hd, rfl, rfl, rfl⟩ := h
      have hd' : d = d' := (Nat.pow_right_injective (by have := F.base_ge; omega)) hd
      subst d'
      rfl
  refine hkeys.trans ?_
  have hcuts : cuts.card ≤ OneBase.cutLimit F t := by
    have h := cutSpace_card (table F) E L U A B t
    simp only [E, oneBaseEnvelope, maxOffset] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (powers_card ..)))
  have hperiod : (E.periods t).card ≤ t * F.maxExponent + 1 := powers_card ..
  simp only [keys, Finset.card_product, Finset.card_range, OneBase.stateLimit, pow_two, Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul hperiod (Nat.mul_le_mul_left _ (Nat.mul_le_mul hcuts hcuts))

open scoped Classical in
theorem counts_agree (F : OneBase.Table) (L U T A B : ℕ) :
    exactCount (table F) L U T A B = OneBase.exactCount F L U T A B ∧
    byTimeCount (table F) L U T A B = OneBase.byTimeCount F L U T A B := by
  constructor
  · rw [exact_correct, OneBase.exact_correct]
    simp [ReachesAt, OrbitValue, OneBase.orbit_iterate, Set.mem_Icc]
  · rw [byTime_correct, OneBase.byTime_correct]
    simp [HitsBy, FirstVisit, ReachesAt, OrbitValue, OneBase.HitsBy,
      OneBase.FirstVisit, OneBase.Visit, OneBase.ReachesAt]

open scoped Classical in
/-- The counting and frontier conclusions of the landed entry. -/
theorem windowCounting (F : OneBase.Table) (L U T A B : ℕ) :
    OneBase.exactCount F L U T A B =
      ((Finset.Icc L U).filter fun x => ∃ z,
        (fun o : Option ℕ => o.bind F.step)^[T] (some x) = some z ∧ z ∈ Set.Icc A B).card ∧
    OneBase.byTimeCount F L U T A B =
      ((Finset.Icc L U).filter fun x => OneBase.HitsBy F x T A B).card ∧
    ∀ byTime t, (OneBase.stateKeys F byTime L U T A B t).card ≤ OneBase.stateLimit F t := by
  obtain ⟨hexact, hbyTime⟩ := counts_agree F L U T A B
  refine ⟨?_, ?_, fun byTime t => state_count F byTime L U T A B t⟩
  · rw [← hexact, exact_correct]
    simp [ReachesAt, OrbitValue, OneBase.orbit_iterate, Set.mem_Icc]
  · rw [← hbyTime, byTime_correct]
    simp [HitsBy, FirstVisit, ReachesAt, OrbitValue, OneBase.HitsBy,
      OneBase.FirstVisit, OneBase.Visit, OneBase.ReachesAt]

end Unified.LandedOneBase

#print axioms Unified.LandedOneBase.frontier_projects
#print axioms Unified.LandedOneBase.windowCounting

private def duplicateImageTable : OneBase.Table where
  modulus := 2
  modulus_pos := by decide
  base := 2
  base_ge := by decide
  rows _ := .expand 0 0
  integral := by intro r k c h; cases h

#guard (OneBase.stateKeys duplicateImageTable false 0 3 2 0 0 1).card == 2
#guard (Unified.stateKeys (Unified.LandedOneBase.table duplicateImageTable) false 0 3 2 0 0 1).card == 1
