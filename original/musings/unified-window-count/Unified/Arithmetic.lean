module

public import Unified.Bounds
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Unified

/-- Denominator of a nonnegative rational given by integer numerator and denominator. -/
def reducedDenominator (n d : ℕ) : ℕ := d / n.gcd d

theorem rat_denominator (n d : ℕ) (hd : 0 < d) :
    ((n : ℚ) / d).den = reducedDenominator n d := by
  change (((n : ℤ) : ℚ) / ((d : ℤ) : ℚ)).den = _
  rw [← Rat.divInt_eq_div, Rat.den_divInt]
  simp [reducedDenominator, hd.ne', Nat.gcd_comm]

/-- A reduced next slope with numerator `p` and denominator `g` forces
exactly the new factor `g` into the prefix lcm, even when `p` and `Q` share factors. -/
theorem lcm_denominator (Q p g : ℕ) (h : p.Coprime g) :
    Q.lcm (reducedDenominator p (Q * g)) = Q * g := by
  unfold reducedDenominator
  rw [h.symm.gcd_mul_right_cancel_right]
  let d := p.gcd Q
  have hd : d ∣ Q := Nat.gcd_dvd_right _ _
  have hc : d.Coprime g := h.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  rw [Nat.mul_comm Q g, Nat.mul_div_assoc g hd, Nat.mul_comm g (Q / d)]
  conv_lhs => enter [1]; rw [← Nat.div_mul_cancel hd]
  rw [Nat.lcm_mul_left, Nat.Coprime.lcm_eq_mul hc, ← Nat.mul_assoc, Nat.div_mul_cancel hd,
    Nat.mul_comm Q g]

theorem live_period (F : Table) (p q : Cursor) (g n Q : ℕ)
    (hj : F.jump p = .live g n q) (hQ : 0 < Q) :
    Q.lcm ((q.numerator : ℚ) / (Q * g : ℕ)).den = Q * g := by
  have hf := live_factors F p hj
  have hg := Nat.pos_of_dvd_of_pos hf.1 F.modulus_pos
  have hc : q.numerator.Coprime g := by
    obtain ⟨_, _, _, _, _, h₁, h₂, _⟩ := live_data F p hj
    rw [h₁, h₂]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ F.modulus_pos)
  rw [rat_denominator _ _ (Nat.mul_pos hQ hg)]
  exact lcm_denominator Q q.numerator g hc

theorem live_slope_product (F : Table) (p q : Cursor) (g n Q : ℕ)
    (hj : F.jump p = .live g n q) (hQ : 0 < Q) :
    ((n : ℚ) / F.modulus) / Q = (q.numerator : ℚ) / (Q * g : ℕ) := by
  have hf := live_factors F p hj
  have hg := Nat.pos_of_dvd_of_pos hf.1 F.modulus_pos
  have hm : (F.modulus : ℚ) ≠ 0 := by exact_mod_cast F.modulus_pos.ne'
  have hQ' : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have he : (F.modulus : ℚ) * q.numerator = (n : ℚ) * g := by exact_mod_cast hf.2.2
  push_cast
  field_simp
  exact he.symm

/-- The slope product for a prefix, given its coefficients in reverse order. -/
def Table.slopeProduct (F : Table) (coefficients : List ℕ) : ℚ :=
  (coefficients.map fun a => (a : ℚ) / F.modulus).prod

/-- Lcm of the reduced denominators of all cumulative slope products, including
the empty prefix. Tails of the reversed list are chronological prefixes. -/
def Table.prefixPeriod (F : Table) : List ℕ → ℕ
  | [] => 1
  | a :: as => (F.prefixPeriod as).lcm (F.slopeProduct (a :: as)).den

theorem LivePrefix.period_product {F : Table} {t Q u coefficients p}
    (h : LivePrefix F t p Q u coefficients) :
    0 < Q ∧ Q = F.prefixPeriod coefficients ∧ (p.numerator : ℚ) = Q * F.slopeProduct coefficients := by
  induction h with
  | initial => simp [Table.prefixPeriod, Table.slopeProduct]
  | @step t Q u p coefficients previous g n q hj v hv ih =>
    obtain ⟨hQ, hperiod, hproduct⟩ := ih
    obtain ⟨a, c, ha, hr, hn, _, _, _⟩ := live_data F p hj
    have hg := Nat.pos_of_dvd_of_pos (live_factors F p hj).1 F.modulus_pos
    have hQrat : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hmrat : (F.modulus : ℚ) ≠ 0 := by exact_mod_cast F.modulus_pos.ne'
    have hgQrat : ((Q * g : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos hQ hg).ne'
    have hnext : F.slopeProduct ((F.row p.value).coefficient :: coefficients) =
        (q.numerator : ℚ) / (Q * g : ℕ) := by
      rw [← live_slope_product F p q g n Q hj hQ, hn, hr]
      change (a : ℚ) / F.modulus * F.slopeProduct coefficients = _
      push_cast
      rw [hproduct]
      field_simp [hmrat, hQrat]
    refine ⟨Nat.mul_pos hQ hg, ?_, ?_⟩
    · simp only [Table.prefixPeriod, ← hperiod, hnext]
      exact (live_period F p q g n Q hj hQ).symm
    · exact ((div_eq_iff hgQrat).mp hnext.symm).trans (mul_comm ..)

theorem orbit_succ_step (F : Table) (t x : ℕ) :
    F.orbit (t + 1) x = (F.orbit t x).bind F.step := by
  induction t generalizing x with
  | zero => simp [Table.orbit]
  | succ t ih =>
    change (F.step x).bind (F.orbit (t + 1)) = ((F.step x).bind (F.orbit t)).bind F.step
    cases F.step x <;> simp only [Option.bind_none, Option.bind_some, ih]

theorem LivePrefix.seed_and_value {F : Table} {t Q u coefficients p}
    (h : LivePrefix F t p Q u coefficients) :
    u < F.modulus * Q ∧ ∀ k, F.orbit t (F.modulus * Q * k + u) = some (p.eval F k) := by
  induction h with
  | initial r hr => simpa [Table.orbit, Cursor.eval, Cursor.scale] using hr
  | @step t Q u p coefficients previous g n q hj v hv ih =>
    obtain ⟨hu, horbit⟩ := ih
    have hstep := (live_factors F p hj).2.2
    refine ⟨?_, fun k => ?_⟩
    · calc
        u + F.modulus * Q * v < F.modulus * Q + F.modulus * Q * v := by omega
        _ = F.modulus * Q * (v + 1) := by ring
        _ ≤ F.modulus * Q * g := Nat.mul_le_mul_left _ (by omega)
        _ = _ := Nat.mul_assoc ..
    · have he : F.modulus * (Q * g) * k + (u + F.modulus * Q * v) =
          F.modulus * Q * (g * k + v) + u := by ring
      rw [he, orbit_succ_step, horbit, Option.bind_some, jump_step, hj]
      simp only [Cursor.eval, Cursor.scale, hstep]
      congr 1
      ring

theorem frontier_period_product (F : Table) (byTime : Bool) (L U T A B t : ℕ)
    {e : Entry} (he : e ∈ frontier F byTime L U T A B t) :
    ∃ u coefficients, coefficients.length = t ∧ u < F.modulus * e.1.period ∧
      e.1.period = F.prefixPeriod coefficients ∧
      (e.1.cursor.numerator : ℚ) = e.1.period * F.slopeProduct coefficients ∧
      (∀ k, F.orbit t (F.modulus * e.1.period * k + u) = some (e.1.cursor.eval F k)) ∧
      e.1.cursor.value < e.1.cursor.numerator * bound F t := by
  obtain ⟨_, _, hC, _, _, ⟨u, coefficients, h⟩, _⟩ :=
    frontier_good F (divisorEnvelope F) byTime L U T A B t he
  obtain ⟨_, hQ, hP⟩ := h.period_product
  obtain ⟨hu, hvalue⟩ := h.seed_and_value
  exact ⟨u, coefficients, h.length, hu, hQ, hP, hvalue, hC⟩

theorem live_affine (F : Table) (x a c : ℕ) (ha : 0 < a)
    (hr : F.row x = .live a c ha) :
    ∃ y ∈ F.step x, (y : ℚ) =
      ((a : ℚ) / F.modulus) * x + (c - ((a : ℚ) / F.modulus) * (x % F.modulus : ℕ)) := by
  refine ⟨a * (x / F.modulus) + c, by simp [Table.step, hr], ?_⟩
  have h := Nat.mod_add_div x F.modulus
  have h' : (x % F.modulus : ℕ) + (F.modulus : ℚ) * (x / F.modulus : ℕ) = x := by
    exact_mod_cast h
  have hm : (F.modulus : ℚ) ≠ 0 := by exact_mod_cast F.modulus_pos.ne'
  push_cast
  field_simp
  linear_combination (a : ℚ) * h'

/-- Dividing each affine recurrence by the cumulative slope telescopes.
The fixed `Q` may be taken to be the final common denominator. -/
theorem normalized_unrolling (Q : ℚ) (hQ : Q ≠ 0) (slope offset X S : ℕ → ℚ)
    (hS0 : S 0 = 1) (hS : ∀ i, S (i + 1) = slope i * S i)
    (hX : ∀ i, X (i + 1) = slope i * X i + offset i)
    (hpos : ∀ i, S i ≠ 0) (t : ℕ) :
    X t / (Q * S t) =
      X 0 / Q + ∑ j ∈ Finset.range t, offset j / (Q * S (j + 1)) := by
  induction t with
  | zero => simp [hS0]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, hX t]
    have hslope : slope t ≠ 0 := by
      intro h
      exact hpos (t + 1) (by simp [hS, h])
    rw [hS t]
    field_simp [hQ, hpos t, hslope]

end Unified
