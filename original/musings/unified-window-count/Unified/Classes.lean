module

public import Unified.Bounds

@[expose] public section

namespace Unified

theorem live_of_dvd_left (F : Table) (p q : Cursor) (g n : ℕ)
    (h : F.jump p = .live g n q) (hd : n ∣ F.modulus) :
    g = F.modulus / n ∧ q.numerator = 1 := by
  obtain ⟨a, c, ha, _, hn, hg, hq, _⟩ := live_data F p h
  have hn' : 0 < n := hn ▸ Nat.mul_pos ha p.positive
  exact ⟨by simpa [Nat.gcd_eq_left hd] using hg,
    by simpa only [Nat.gcd_eq_left hd, Nat.div_self hn'] using hq⟩

theorem live_of_dvd_right (F : Table) (p q : Cursor) (g n : ℕ)
    (h : F.jump p = .live g n q) (hd : F.modulus ∣ n) :
    g = 1 ∧ q.numerator = n / F.modulus := by
  obtain ⟨_, _, _, _, _, hg, hq, _⟩ := live_data F p h
  exact ⟨by simpa only [Nat.gcd_eq_right hd, Nat.div_self F.modulus_pos] using hg,
    by simpa [Nat.gcd_eq_right hd] using hq⟩

theorem reciprocal_step (F : Table) (H : Reciprocal F) {p q : Cursor} {g n : ℕ}
    (hp : p.numerator = 1) (hj : F.jump p = .live g n q) : q.numerator = 1 := by
  obtain ⟨a, c, ha, hr, hn, _, _, _⟩ := live_data F p hj
  apply (live_of_dvd_left F p q g n hj ?_).2
  simpa [hn, hp] using H ⟨_, Nat.mod_lt _ F.modulus_pos⟩ a c ha hr

theorem reciprocal_prefix (F : Table) (H : Reciprocal F) (t : ℕ)
    {p : Cursor} (hp : p ∈ F.prefixes t) : p.numerator = 1 := by
  induction t generalizing p with
  | zero =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    rfl
  | succ t ih =>
    obtain ⟨prev, hv, hp⟩ := List.mem_flatMap.mp hp
    cases hj : F.jump prev with
    | halt => simp [hj] at hp
    | constant c => simp [hj] at hp
    | live g n q =>
      rw [hj] at hp
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hp
      exact reciprocal_step F H (q := q) (ih hv) hj

theorem fold_exposure_eq_one (F : Table) (xs : List Cursor)
    (H : ∀ p ∈ xs, ∀ g n q, F.jump p = .live g n q → 1 < g → q.numerator = 1) :
    xs.foldl (fun R p =>
      match F.jump p with
      | .live g _ q => if 1 < g then max R q.numerator else R
      | _ => R) 1 = 1 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have htail := ih (fun p' hp' => H p' (List.mem_cons_of_mem _ hp'))
    simp only [List.foldl_cons]
    cases hj : F.jump p with
    | halt => exact htail
    | constant c => exact htail
    | live g n q =>
      by_cases hg : 1 < g
      · simpa [hj, hg, H p List.mem_cons_self g n q hj hg] using htail
      · simpa [hj, hg] using htail

theorem exposure_eq_one (F : Table)
    (H : ∀ t p, p ∈ F.prefixes t →
      ∀ g n q, F.jump p = .live g n q → 1 < g → q.numerator = 1) (t : ℕ) :
    F.exposureLimit t = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Table.exposureLimit, ih]
    exact fold_exposure_eq_one F _ (H t)

theorem reciprocal_exposure (F : Table) (H : Reciprocal F) (t : ℕ) :
    F.exposureLimit t = 1 :=
  exposure_eq_one F (fun t _ hp _ _ _ hj _ => reciprocal_step F H (reciprocal_prefix F H t hp) hj) t

def powers (b m : ℕ) : Finset ℕ := (Finset.range (m + 1)).image (b ^ ·)

theorem mem_powers {b m x : ℕ} : x ∈ powers b m ↔ ∃ e ≤ m, b ^ e = x := by
  simp [powers]

theorem powers_card (b m : ℕ) : (powers b m).card ≤ m + 1 :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

theorem one_base_step (F : Table) (b K : ℕ) (_hb : 2 ≤ b) (H : OneBase F b K)
    {p q : Cursor} {g n e : ℕ} (hp : p.numerator = b ^ e)
    (hj : F.jump p = .live g n q) :
    ∃ d ≤ K, ∃ f ≤ e + K, g = b ^ d ∧ q.numerator = b ^ f ∧ (1 < g → f = 0) := by
  obtain ⟨a, c, ha, hr, hn, _, _, _⟩ := live_data F p hj
  obtain ⟨k, hk, h | h⟩ := H ⟨_, Nat.mod_lt _ F.modulus_pos⟩ a c ha hr
  · have hN : n = F.modulus * b ^ (k + e) := by rw [hn, h, hp, pow_add, Nat.mul_assoc]
    obtain ⟨hg, hq⟩ := live_of_dvd_right F p q g n hj ⟨_, hN⟩
    exact ⟨0, by omega, k + e, by omega, by simp [hg],
      hq.trans (Nat.div_eq_of_eq_mul_right F.modulus_pos hN), by omega⟩
  · by_cases he : e ≤ k
    · have hM : F.modulus = n * b ^ (k - e) := by
        rw [hn, hp, Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le he, h]
      obtain ⟨hg, hq⟩ := live_of_dvd_left F p q g n hj ⟨_, hM⟩
      exact ⟨k - e, by omega, 0, by omega,
        hg.trans (Nat.div_eq_of_eq_mul_right (hn ▸ Nat.mul_pos ha p.positive) hM),
        by simp [hq], fun _ => rfl⟩
    · have hN : n = F.modulus * b ^ (e - k) := by
        rw [← h, hn, hp, Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ e)]
      obtain ⟨hg, hq⟩ := live_of_dvd_right F p q g n hj ⟨_, hN⟩
      exact ⟨0, by omega, e - k, by omega, by simp [hg],
        hq.trans (Nat.div_eq_of_eq_mul_right F.modulus_pos hN), by omega⟩

def oneBaseEnvelope (F : Table) (b K : ℕ) (hb : 2 ≤ b) (H : OneBase F b K) : Envelope F where
  periods t := powers b (t * K)
  numerators t := powers b (t * K)
  scales t := powers b (2 * (t * K))
  anchors _ := {1}
  initial := by simp [mem_powers]
  numerator_scale t p h := by
    obtain ⟨e, he, rfl⟩ := mem_powers.mp h
    exact mem_powers.mpr ⟨e, by omega, rfl⟩
  period_step t p q g n Q hj hp hQ := by
    obtain ⟨e, he, heq⟩ := mem_powers.mp hp
    obtain ⟨d, hd, _, _, rfl, _, _⟩ := one_base_step F b K hb H heq.symm hj
    obtain ⟨f, hf, rfl⟩ := mem_powers.mp hQ
    exact mem_powers.mpr ⟨f + d, by rw [Nat.add_mul]; omega, pow_add ..⟩
  numerator_step t p q g n hj hp := by
    obtain ⟨e, he, heq⟩ := mem_powers.mp hp
    obtain ⟨_, _, f, hf, _, hq, _⟩ := one_base_step F b K hb H heq.symm hj
    exact mem_powers.mpr ⟨f, by rw [Nat.add_mul]; omega, hq.symm⟩
  scale_step t p q g n k hj hp hk := by
    obtain ⟨e, he, heq⟩ := mem_powers.mp hp
    obtain ⟨d, hd, _, _, rfl, _, _⟩ := one_base_step F b K hb H heq.symm hj
    obtain ⟨f, hf, rfl⟩ := mem_powers.mp hk
    exact mem_powers.mpr ⟨f + d, by rw [Nat.add_mul]; omega, pow_add ..⟩
  anchor_step t p q g n hj hp hg := by
    obtain ⟨e, he, heq⟩ := mem_powers.mp hp
    obtain ⟨_, _, f, _, _, hq, hreset⟩ := one_base_step F b K hb H heq.symm hj
    simp [hq, hreset hg]
  anchor_mono _ := Finset.Subset.rfl

theorem one_base_prefix (F : Table) (b K : ℕ) (hb : 2 ≤ b) (H : OneBase F b K)
    (t : ℕ) {p : Cursor} (hp : p ∈ F.prefixes t) : p.numerator ∈ powers b (t * K) := by
  induction t generalizing p with
  | zero =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact mem_powers.mpr ⟨0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨prev, hv, hp⟩ := List.mem_flatMap.mp hp
    cases hj : F.jump prev with
    | halt => simp [hj] at hp
    | constant c => simp [hj] at hp
    | live g n q =>
      rw [hj] at hp
      obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hp
      exact (oneBaseEnvelope F b K hb H).numerator_step t prev q g n hj (ih hv)

theorem one_base_exposure (F : Table) (b K : ℕ) (hb : 2 ≤ b) (H : OneBase F b K)
    (t : ℕ) : F.exposureLimit t = 1 := by
  apply exposure_eq_one F _ t
  intro i p hp g n q hj hg
  have h := (oneBaseEnvelope F b K hb H).anchor_step i p q g n hj
    (one_base_prefix F b K hb H i hp) hg
  exact Finset.mem_singleton.mp h

theorem one_base_state_count (F : Table) (b K : ℕ) (hb : 2 ≤ b) (H : OneBase F b K)
    (byTime : Bool) (L U T A B t : ℕ) :
    (stateKeys F byTime L U T A B t).card ≤ oneBaseLimit F K t := by
  have h := state_count_envelope F (oneBaseEnvelope F b K hb H) byTime L U T A B t
  simp only [oneBaseEnvelope, Finset.card_singleton, one_base_exposure F b K hb H, Nat.mul_one,
    Nat.one_mul] at h
  refine h.trans ?_
  unfold oneBaseLimit
  have hP := Nat.mul_le_mul_left (t + 1) (powers_card b (t * K))
  have hC := Nat.mul_le_mul_right (t * F.maxOffset + 2)
    (Nat.mul_le_mul_left 4 (powers_card b (2 * (t * K))))
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hP) (Nat.pow_le_pow_left hC 2)

end Unified
