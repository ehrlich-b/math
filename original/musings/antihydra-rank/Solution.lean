/-
Copyright (c) 2026 Bryan Ehrlich.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rank of the Antihydra survival matrix -/

open Function Polynomial
open scoped BigOperators

@[expose] public section

namespace AntihydraRank

/-- The value update, for both parities. -/
def H (x : ℕ) : ℕ := 3 * x / 2

/-- The first `n` parity digits, with `true` denoting odd. -/
def parityDigits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, x => (x % 2 == 1) :: parityDigits n (H x)

/-- Credit after processing a word, with even steps earning two and odd steps spending one. -/
def credit (c : ℤ) (w : List Bool) : ℤ := c + 2 * (w.count false : ℤ) - w.count true

/-- Survival means the initial credit and every subsequent prefix balance are nonnegative. -/
def Safe (c : ℤ) (w : List Bool) : Prop := ∀ i : ℕ, 0 ≤ credit c (w.take i)

/-- Survival of the seed with a fixed leading one and low `T` bits `v`. -/
def F (T v : ℕ) : Prop := Safe 0 (parityDigits T (2 ^ T + v))

/-- The high block has `2*k+1` bits. -/
noncomputable def M (K : Type*) [Semiring K] (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ (2*k+1))) K :=
  open Classical in
  Matrix.of fun r q => if F (k + (2*k+1)) (r.val + 2 ^ k * q.val) then 1 else 0

/-- The shift by one on functions on the cyclic group. -/
private def shift (h : ℕ) : Module.End (ZMod 2) (ZMod (2 ^ (h + 1)) → ZMod 2) where
  toFun f z := f (z + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_pow (h n : ℕ) (f : ZMod (2 ^ (h + 1)) → ZMod 2)
    (z : ZMod (2 ^ (h + 1))) : ((shift h)^n) f z = f (z + n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (shift h), Module.End.mul_apply]
    change ((shift h)^n) f (z + 1) = _
    rw [ih, Nat.cast_succ]
    congr 1
    ac_rfl

/-- A polynomial annihilating a sequence whose half-period shift changes it has large degree. -/
private theorem annihilator_degree (h : ℕ) (f : ZMod (2 ^ (h + 1)) → ZMod 2)
    (hf : ∃ z, f (z + (2 ^ h : ℕ)) ≠ f z)
    (P : (ZMod 2)[X]) (hP : P ≠ 0) (hann : aeval (shift h) P f = 0) :
    2 ^ h < P.natDegree := by
  let I : Ideal (ZMod 2)[X] :=
    { carrier := {p | aeval (shift h) p f = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        change aeval (shift h) (a+b) f = 0
        rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
      smul_mem' := by
        intro a b hb
        change aeval (shift h) b f = 0 at hb
        change aeval (shift h) (a*b) f = 0
        rw [map_mul, Module.End.mul_apply, hb, map_zero] }
  have mem (p : (ZMod 2)[X]) : p ∈ I ↔ aeval (shift h) p f = 0 := Iff.rfl
  let X1 : (ZMod 2)[X] := X - C 1
  have hx : ∀ n : ℕ, aeval (shift h) (X1 ^ (2 ^ n)) = shift h ^ (2 ^ n) - 1 := by
    intro n
    have hp : X1 ^ (2 ^ n) = X ^ (2 ^ n) - 1 := by
      change (X - C 1) ^ (2 ^ n) = _
      rw [sub_pow_char_pow (p := 2) (n := n), C_1, one_pow]
    rw [hp, map_sub, map_pow, aeval_X, map_one]
  have hfull : X1 ^ (2 ^ (h + 1)) ∈ I := by
    rw [mem, hx]
    funext z
    change ((shift h)^(2 ^ (h + 1))) f z - f z = 0
    rw [shift_pow, ZMod.natCast_self, add_zero, sub_self]
  have hhalf : X1 ^ (2 ^ h) ∉ I := by
    obtain ⟨z, hz⟩ := hf
    rw [mem, hx]
    intro he
    have hz' := congrFun he z
    change ((shift h)^(2^h)) f z - f z = 0 at hz'
    rw [shift_pow] at hz'
    exact hz (sub_eq_zero.mp hz')
  let g := Submodule.IsPrincipal.generator I
  have hg (p : (ZMod 2)[X]) : p ∈ I ↔ g ∣ p := by
    rw [← Ideal.span_singleton_generator I, Ideal.mem_span_singleton]
  obtain ⟨d, _, hd⟩ := (dvd_prime_pow (prime_X_sub_C (1 : ZMod 2)) _).mp ((hg _).mp hfull)
  have hd' : 2 ^ h < d := by
    by_contra! hd'
    exact hhalf ((hg _).mpr (hd.dvd.trans (pow_dvd_pow X1 hd')))
  have hdiv : X1 ^ d ∣ P := hd.dvd'.trans ((hg _).mp hann)
  have hdeg : (X1 ^ d).natDegree ≤ P.natDegree := natDegree_le_of_dvd hdiv hP
  change ((X - C (1 : ZMod 2)) ^ d).natDegree ≤ P.natDegree at hdeg
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
  exact hd'.trans_le hdeg

private theorem full_translate_independence (h : ℕ) (f : ZMod (2 ^ (h + 1)) → ZMod 2)
    (hf : ∃ z, f (z + (2 ^ h : ℕ)) ≠ f z) :
    LinearIndependent (ZMod 2) (fun s : Fin (2 ^ h) => fun z => f (z + (s.val : ℕ))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha s
  let P : (ZMod 2)[X] := ∑ i : Fin (2 ^ h), monomial i.val (a i)
  have heval : aeval (shift h) P f = 0 := by
    dsimp only [P]
    rw [map_sum, LinearMap.sum_apply]
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    convert ha using 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact funext (shift_pow h i.val f)
  have hcoeff (i : Fin (2 ^ h)) : P.coeff i.val = a i := by
    simp only [P, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · exact fun j _ hj => if_neg (fun h => hj (Fin.ext h))
    · exact fun hi => (hi (Finset.mem_univ i)).elim
  have hdeg : P.natDegree ≤ 2 ^ h := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    simp only [P, finsetSum_coeff, coeff_monomial]
    exact Finset.sum_eq_zero (fun i _ => if_neg (Nat.ne_of_lt (i.isLt.trans hj)))
  have hp : P = 0 := by
    by_contra hp
    exact (annihilator_degree h f hf P hp heval).not_ge hdeg
  simpa [hp] using (hcoeff s).symm

/-- For a sequence on `ZMod (2^(h+1))` that changes under a half-period shift,
any distinct shifts less than the half period give linearly independent translates. -/
theorem translates_independent {ι : Type*} (h : ℕ) (f : ZMod (2 ^ (h + 1)) → ZMod 2)
    (hf : ∃ z, f (z + (2 ^ h : ℕ)) ≠ f z)
    (s : ι ↪ Fin (2 ^ h)) :
    LinearIndependent (ZMod 2) (fun i => fun z => f (z + ((s i).val : ℕ))) :=
  (full_translate_independence h f hf).comp s s.injective

private theorem H_add_even (u v : ℕ) : H (u + 2 * v) = H u + 3 * v := by
  unfold H
  omega

private theorem iterate_H_shift (k u v : ℕ) :
    H^[k] (u + 2 ^ k * v) = H^[k] u + 3 ^ k * v := by
  induction k generalizing u v with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      pow_succ' 2 k, mul_assoc, H_add_even, mul_left_comm 3 (2 ^ k) v, ih,
      pow_succ 3 k, mul_assoc]

private theorem parityDigits_add (k l x : ℕ) :
    parityDigits (k + l) x = parityDigits k x ++ parityDigits l (H^[k] x) := by
  induction k generalizing x with
  | zero => simp [parityDigits]
  | succ k ih =>
    rw [Nat.succ_add, parityDigits, parityDigits, Function.iterate_succ_apply]
    simp [ih]

private theorem parityDigits_shift (k u v : ℕ) :
    parityDigits k (u + 2 ^ k * v) = parityDigits k u := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ' 2 k, mul_assoc, parityDigits, parityDigits, H_add_even,
      mul_left_comm 3 (2 ^ k) v, ih]
    congr 2
    omega

private theorem parityDigits_length (k x : ℕ) : (parityDigits k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [parityDigits, ih]

private theorem parityDigits_mod (k x : ℕ) : parityDigits k (x % 2^k) = parityDigits k x := by
  conv_rhs => rw [← Nat.mod_add_div x (2^k), parityDigits_shift]

private theorem parityDigits_lifts (k x : ℕ) :
    parityDigits (k+1) (x + 2^k) =
      parityDigits k x ++ [!(H^[k] x % 2 == 1)] := by
  rw [parityDigits_add, ← mul_one (2^k), parityDigits_shift, iterate_H_shift, mul_one]
  obtain ⟨a, ha⟩ := (by decide : Odd (3 : ℕ)).pow (n := k)
  simp only [parityDigits, List.append_cancel_left_eq, List.cons.injEq, and_true]
  by_cases he : H^[k] x % 2 = 1
  · have ho : (H^[k] x + 3^k) % 2 ≠ 1 := by omega
    simp [he, ho]
  · have ho : (H^[k] x + 3^k) % 2 = 1 := by omega
    simp [he, ho]

private theorem parityDigits_lifts_ne (k x : ℕ) :
    parityDigits (k+1) x ≠ parityDigits (k+1) (x + 2^k) := by
  rw [parityDigits_lifts, parityDigits_add k 1]
  cases hb : (H^[k] x % 2 == 1) <;> simp [parityDigits, hb]

private theorem parityDigits_injective (k : ℕ) :
    Function.Injective (fun r : Fin (2^k) => parityDigits k r.val) := by
  induction k with
  | zero =>
    change Function.Injective (fun r : Fin 1 => parityDigits 0 r.val)
    exact fun _ _ _ => Subsingleton.elim _ _
  | succ k ih =>
    intro x y h
    let d := 2^k
    have hd : 0 < d := by dsimp [d]; positivity
    have hx : x.val < d * 2 := x.isLt
    have hy : y.val < d * 2 := y.isLt
    have hp : parityDigits k x.val = parityDigits k y.val := by
      have ht := congrArg (List.take k) h
      simpa [parityDigits_add k 1, List.take_append, parityDigits_length] using ht
    have hr : x.val % d = y.val % d := by
      refine congrArg Fin.val (ih (a₁ := ⟨x.val % d, Nat.mod_lt _ hd⟩)
        (a₂ := ⟨y.val % d, Nat.mod_lt _ hd⟩) ?_)
      change parityDigits k (x.val % 2^k) = parityDigits k (y.val % 2^k)
      rw [parityDigits_mod, parityDigits_mod]
      exact hp
    have decomp (v : ℕ) (hv : v < d * 2) : v = v % d ∨ v = v % d + d := by
      have hq : v / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using hv)
      have he : v / d = 0 ∨ v / d = 1 := by
        generalize hvalue : v / d = a at hq ⊢
        clear hvalue
        omega
      have hmod := Nat.mod_add_div v d
      obtain he | he := he
      · left
        simpa [he] using hmod.symm
      · right
        simpa [he] using hmod.symm
    apply Fin.ext
    change parityDigits (k+1) x.val = parityDigits (k+1) y.val at h
    obtain xx | xx := decomp x.val hx <;> obtain yy | yy := decomp y.val hy
    · omega
    · exfalso
      apply parityDigits_lifts_ne k x.val
      rw [← show y.val = x.val + 2^k by unfold d at *; omega]
      exact h
    · exfalso
      apply parityDigits_lifts_ne k y.val
      rw [← show x.val = y.val + 2^k by unfold d at *; omega]
      exact h.symm
    · omega

private noncomputable def parityEquiv (k : ℕ) : Fin (2^k) ≃ List.Vector Bool k := by
  let f (r : Fin (2^k)) : List.Vector Bool k := ⟨parityDigits k r.val, parityDigits_length k _⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · exact fun x y h => parityDigits_injective k (congrArg Subtype.val h)
  · simp

private theorem credit_append (c : ℤ) (u v : List Bool) :
    credit c (u ++ v) = credit (credit c u) v := by
  simp only [credit, List.count_append, Nat.cast_add]
  ring

private theorem safe_append (c : ℤ) (u v : List Bool) :
    Safe c (u ++ v) ↔ Safe c u ∧ Safe (credit c u) v := by
  constructor
  · intro hs
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ≤ u.length
      · simpa [List.take_append, Nat.sub_eq_zero_of_le hi] using hs i
      · have hu := hs u.length
        simpa [List.take_of_length_le (by omega : u.length ≤ i), List.take_append] using hu
    · have hlen : u.length ≤ u.length + i := Nat.le_add_right _ _
      simpa [List.take_append, List.take_of_length_le hlen, credit_append] using hs (u.length + i)
  · rintro ⟨hu, hv⟩ i
    by_cases hi : i ≤ u.length
    · simpa [List.take_append, Nat.sub_eq_zero_of_le hi] using hu i
    · simpa [List.take_append, List.take_of_length_le (by omega : u.length ≤ i), credit_append]
        using hv (i - u.length)

private def oddStep : DyckStep → Bool
  | .U => false
  | .D => true

private theorem oddStep_injective : Function.Injective oddStep := by
  intro a b h
  cases a <;> cases b <;> simp_all [oddStep]

private theorem counts_map_oddStep (w : List DyckStep) :
    (w.map oddStep).count false = w.count DyckStep.U ∧
      (w.map oddStep).count true = w.count DyckStep.D := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp [oddStep, ih.1, ih.2]

private theorem dyck_safe (w : DyckWord) : Safe 0 (w.toList.map oddStep) := by
  intro i
  rw [← List.map_take]
  have hd := w.count_D_le_count_U i
  simp only [credit, (counts_map_oddStep _).1, (counts_map_oddStep _).2]
  omega

private theorem dyck_credit (w : DyckWord) :
    credit 0 (w.toList.map oddStep) = w.semilength := by
  simp only [credit, (counts_map_oddStep _).1, (counts_map_oddStep _).2,
    w.count_U_eq_count_D, DyckWord.semilength_eq_count_D]
  ring

/-- Each Dyck word gives a different surviving residue with the same final credit. -/
private noncomputable def dyckRows (k : ℕ) (he : 2 * (k/2) = k) :
    {w : DyckWord // w.semilength = k/2} ↪ Fin (2^k) where
  toFun w := (parityEquiv k).symm
    ⟨w.val.toList.map oddStep, by rw [List.length_map, ← w.val.two_mul_semilength_eq_length, w.prop, he]⟩
  inj' := by
    intro a b hab
    have hw := (parityEquiv k).symm.injective hab
    apply Subtype.ext
    apply DyckWord.ext
    exact List.map_injective_iff.mpr oddStep_injective (congrArg Subtype.val hw)

private theorem dyckRows_digits (k : ℕ) (he : 2 * (k/2) = k)
    (w : {w : DyckWord // w.semilength = k/2}) :
    parityDigits k (dyckRows k he w).val = w.val.toList.map oddStep := by
  exact congrArg Subtype.val ((parityEquiv k).apply_symm_apply _)

private theorem choose_le_dyck_rows (k : ℕ) (hk : 2 ≤ k) (he : 2 * (k/2) = k) :
    Nat.choose k (k/2) ≤ k * Fintype.card {w : DyckWord // w.semilength = k/2} := by
  rw [DyckWord.card_dyckWord_semilength_eq_catalan]
  calc
    Nat.choose k (k/2) = (k/2).centralBinom := by unfold Nat.centralBinom; rw [he]
    _ = (k/2+1) * catalan (k/2) := (succ_mul_catalan_eq_centralBinom _).symm
    _ ≤ k * catalan (k/2) := Nat.mul_le_mul_right _ (by omega)

private theorem H_strictMono : StrictMono H := by
  intro a b h
  unfold H
  omega

private theorem prefix_endpoint (k r q : ℕ) :
    H^[k] (2 ^ (k + (2*k+1)) + (r + 2 ^ k * q)) =
      3 ^ k * 2 ^ (2*k+1) + 3 ^ k * q + H^[k] r := by
  rw [pow_add, show 2 ^ k * 2 ^ (2*k+1) + (r + 2 ^ k * q) =
    r + 2 ^ k * (2 ^ (2*k+1) + q) by ring, iterate_H_shift]
  ring

private theorem prefix_bound (k : ℕ) (r : Fin (2^k)) : H^[k] r.val < 3 ^ k := by
  have he : H^[k] (2^k) = 3^k := by
    simpa [Function.iterate_fixed (show H 0 = 0 by rfl) k] using iterate_H_shift k 0 1
  exact he ▸ (H_strictMono.iterate k) r.isLt

private noncomputable def suffix (k : ℕ) (z : ZMod (2 ^ (2*k+1))) : ZMod 2 :=
  open Classical in
  if Safe (k/2 : ℕ) (parityDigits (2*k+1) z.val) then 1 else 0

private theorem suffix_natCast (k x : ℕ) :
    suffix k (x : ZMod (2 ^ (2*k+1))) =
      (open Classical in if Safe (k/2 : ℕ) (parityDigits (2*k+1) x) then 1 else 0) := by
  rw [suffix, ZMod.val_natCast, parityDigits_mod]

private theorem period_witness (k : ℕ) (he : 2 * (k/2) = k) :
    ∃ z, suffix k (z + (2 ^ (2*k) : ℕ)) ≠ suffix k z := by
  classical
  let m := k/2
  let w := List.replicate m false ++ List.replicate (3*m) true
  have hlen : w.length = 2*k := by simp [w]; omega
  let r := (parityEquiv (2*k)).symm ⟨w, hlen⟩
  have hr : parityDigits (2*k) r.val = w :=
    congrArg Subtype.val ((parityEquiv (2*k)).apply_symm_apply _)
  have hs : Safe (m : ℤ) w := by
    intro i
    simp [w, credit, List.take_append, List.count_append, List.count_replicate]
    omega
  have hc : credit (m : ℤ) w = 0 := by
    simp [w, credit, List.count_append, List.count_replicate]
    omega
  have hd (b : Bool) : Safe (m : ℤ) (w ++ [b]) ↔ b = false := by
    rw [safe_append, hc]
    cases b with
    | false =>
      simp only [hs, true_and, iff_true]
      intro i
      cases i <;> norm_num [credit]
    | true =>
      simp only [hs, true_and, Bool.true_eq_false, iff_false]
      intro hb
      have := hb 1
      norm_num [credit] at this
  use (r.val : ZMod (2^(2*k+1)))
  rw [← Nat.cast_add, suffix_natCast, suffix_natCast, parityDigits_lifts, parityDigits_add (2*k) 1,
    hr, parityDigits, parityDigits, hd, hd]
  cases h : (H^[2*k] r.val % 2 == 1) <;> simp

/-- The low blocks that survive with credit `k/2` after the cut. -/
def Selected (k : ℕ) := {r : Fin (2^k) //
    Safe 0 (parityDigits k r.val) ∧ credit 0 (parityDigits k r.val) = (k/2 : ℕ)}

noncomputable instance (k : ℕ) : Fintype (Selected k) := by
  unfold Selected
  exact Fintype.ofFinite _

private theorem selected_card (k : ℕ) (hk : 2 ≤ k) (he : 2 * (k/2) = k) :
    Nat.choose k (k/2) ≤ k * Fintype.card (Selected k) := by
  let e : {w : DyckWord // w.semilength = k/2} ↪ Selected k :=
    { toFun := fun w => ⟨dyckRows k he w, by
        rw [dyckRows_digits]
        exact ⟨dyck_safe _, by simpa [w.prop] using dyck_credit w.val⟩⟩
      inj' := fun _ _ h => (dyckRows k he).injective (congrArg Subtype.val h) }
  exact (choose_le_dyck_rows k hk he).trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_embedding e))

private theorem suffix_least_period (k : ℕ) (he : 2 * (k/2) = k) :
    Function.minimalPeriod (shift (2*k)) (suffix k) = 2^(2*k+1) := by
  have periodic (d : ℕ) :
      Function.IsPeriodicPt (shift (2*k)) d (suffix k) ↔
        ∀ z, suffix k (z + (d : ℕ)) = suffix k z := by
    change (shift (2*k) : _ → _)^[d] (suffix k) = suffix k ↔ _
    rw [← Module.End.pow_apply]
    constructor
    · intro h z
      simpa only [shift_pow] using congrFun h z
    · intro h
      funext z
      simpa only [shift_pow] using h z
  have hfull := (periodic (2^(2*k+1))).mpr (by
    intro z
    rw [ZMod.natCast_self, add_zero])
  obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hfull.minimalPeriod_dvd
  by_cases h : i = 2*k+1
  · simpa [h] using heq
  · have hdiv : Function.minimalPeriod (shift (2*k)) (suffix k) ∣ 2^(2*k) := by
      rw [heq]
      exact pow_dvd_pow 2 (by omega)
    obtain ⟨z, hz⟩ := period_witness k he
    exact (hz ((periodic _).mp (Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr hdiv) z)).elim

private theorem selected_survival (k : ℕ) (r : Selected k) (q : Fin (2^(2*k+1))) :
    F (k + (2*k+1)) (r.val.val + 2^k * q.val) ↔
      Safe (k/2 : ℕ) (parityDigits (2*k+1) (H^[k] r.val.val + 3^k * q.val)) := by
  unfold F
  rw [parityDigits_add, safe_append, prefix_endpoint]
  have hp : parityDigits k (2^(k+(2*k+1)) + (r.val.val + 2^k*q.val)) =
      parityDigits k r.val.val := by
    rw [pow_add, show 2 ^ k * 2 ^ (2*k+1) + (r.val.val + 2^k*q.val) =
      r.val.val + 2^k * (2^(2*k+1) + q.val) by ring, parityDigits_shift]
  rw [hp, r.prop.2, and_iff_right r.prop.1]
  rw [show 3^k * 2^(2*k+1) + 3^k * q.val + H^[k] r.val.val =
    (H^[k] r.val.val + 3^k*q.val) + 2^(2*k+1) * 3^k by ring, parityDigits_shift]

private theorem selected_independent (k : ℕ) (he : 2 * (k/2) = k) :
    LinearIndependent (ZMod 2) (fun r : Selected k => (M (ZMod 2) k).row r.val) := by
  classical
  let s : Selected k ↪ Fin (2^(2*k)) :=
    { toFun := fun r => ⟨H^[k] r.val.val, (prefix_bound _ _).trans_le (by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by decide) _)⟩
      inj' := fun _ _ h => Subtype.ext (Fin.ext ((H_strictMono.iterate k).injective (congrArg Fin.val h))) }
  have hco : Nat.Coprime (3^k) (2^(2*k+1)) := (by decide : Nat.Coprime 3 2).pow _ _
  let u : (ZMod (2^(2*k+1)))ˣ := ZMod.unitOfCoprime (3^k) hco
  let e₀ : Fin (2^(2*k+1)) ≃ ZMod (2^(2*k+1)) :=
    { toFun := fun q => q.val
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun q => Fin.ext (ZMod.val_natCast_of_lt q.isLt)
      right_inv := ZMod.natCast_zmod_val }
  let e := e₀.trans u.mulLeft
  let L := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e
  have hli := (translates_independent (2*k) (suffix k) (period_witness k he) s).map'
    L.toLinearMap (LinearMap.ker_eq_bot.mpr L.injective)
  have hrows : (fun r : Selected k => (M (ZMod 2) k).row r.val) =
      L.toLinearMap ∘ (fun i z => suffix k (z + ((s i).val : ℕ))) := by
    funext r q
    change (M (ZMod 2) k) r.val q = suffix k (e q + (H^[k] r.val.val : ℕ))
    rw [show e q = ((3^k * q.val : ℕ) : ZMod (2^(2*k+1))) by
      change (u : ZMod (2^(2*k+1))) * (q.val : ZMod (2^(2*k+1))) = _
      rw [ZMod.coe_unitOfCoprime, Nat.cast_mul]]
    rw [add_comm, ← Nat.cast_add, suffix_natCast]
    simp [M, selected_survival]
  rw [hrows]
  exact hli

private theorem independent_rows_rank {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    (A : Matrix I J K) (ha : LinearIndependent K A.row) : A.rank = Fintype.card I := by
  exact ha.rank_matrix

/-- A full row rank integer matrix modulo two has full row rank over the rationals. -/
private theorem rank_rat_of_full_rank_mod_two {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (hA : (A.map (Int.castRingHom (ZMod 2))).rank = Fintype.card I) :
    (A.map (Int.castRingHom ℚ)).rank = Fintype.card I := by
  classical
  let B := A.map (Int.castRingHom (ZMod 2))
  obtain ⟨C, j, hj, hs, hli⟩ := exists_linearIndependent' (ZMod 2) B.col
  let : Finite C := Finite.of_injective j hj
  let : Fintype C := Fintype.ofFinite C
  have hc : Fintype.card C = Fintype.card I := by
    rw [← finrank_span_eq_card hli, hs, ← Matrix.rank_eq_finrank_span_cols]
    exact hA
  have htop : Submodule.span (ZMod 2) (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rwa [← Matrix.rank_eq_finrank_span_cols, Module.finrank_fintype_fun_eq_card]
  let e : I ≃ C := Fintype.equivOfCardEq hc.symm
  let N := A.submatrix id (j ∘ e)
  let N₂ := N.map (Int.castRingHom (ZMod 2))
  have hsurj : Function.Surjective N₂.mulVec := by
    change Function.Surjective N₂.mulVecLin
    rw [← LinearMap.range_eq_top, Matrix.range_mulVecLin]
    change Submodule.span (ZMod 2) (Set.range ((B.col ∘ j) ∘ e)) = ⊤
    rw [e.surjective.range_comp _, hs, htop]
  have hunit := Matrix.mulVec_surjective_iff_isUnit.mp hsurj
  have hn₂ : N₂.det ≠ 0 := (N₂.isUnit_iff_isUnit_det.mp hunit).ne_zero
  have hn : N.det ≠ 0 := by
    intro h
    apply hn₂
    rw [show N₂.det = (Int.castRingHom (ZMod 2)) N.det from (RingHom.map_det _ _).symm, h, map_zero]
  have hnq : (N.map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [show (N.map (Int.castRingHom ℚ)).det = (N.det : ℚ) from
      (RingHom.map_det (Int.castRingHom ℚ) N).symm]
    exact_mod_cast hn
  refine le_antisymm (Matrix.rank_le_card_height _) ?_
  rw [← Matrix.rank_of_det_ne_zero hnq]
  exact Matrix.rank_submatrix_le (A.map (Int.castRingHom ℚ)) id (j ∘ e)

private theorem mod_two_rank (k : ℕ) (he : 2 * (k/2) = k) :
    Fintype.card (Selected k) ≤ (M (ZMod 2) k).rank := by
  let A := (M (ZMod 2) k).submatrix (fun r : Selected k => r.val) id
  have ha := independent_rows_rank A (selected_independent k he)
  rw [← ha]
  exact Matrix.rank_submatrix_le _ _ _

private theorem rational_rank (k : ℕ) (he : 2 * (k/2) = k) :
    Fintype.card (Selected k) ≤ (M ℚ k).rank := by
  classical
  let A := (M ℤ k).submatrix (fun r : Selected k => r.val) id
  have mods : A.map (Int.castRingHom (ZMod 2)) =
      (M (ZMod 2) k).submatrix (fun r : Selected k => r.val) id := by
    ext r q
    by_cases h : F (k + (2*k+1)) (r.val.val + 2^k * q.val) <;> simp [A, M, h]
  have rats : A.map (Int.castRingHom ℚ) =
      (M ℚ k).submatrix (fun r : Selected k => r.val) id := by
    ext r q
    by_cases h : F (k + (2*k+1)) (r.val.val + 2^k * q.val) <;> simp [A, M, h]
  have ha := rank_rat_of_full_rank_mod_two A (by
    rw [mods]
    exact independent_rows_rank _ (selected_independent k he))
  rw [rats] at ha
  rw [← ha]
  exact Matrix.rank_submatrix_le _ _ _

private theorem rank_le_distinct_columns {I J K : Type*} [Fintype J] [Field K]
    (A : Matrix I J K) [Fintype (Set.range A.col)] :
    A.rank ≤ Fintype.card (Set.range A.col) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  simpa using (finrank_span_le_card (R := K) (Set.range A.col))

open Classical in
/-- The binary rank bound for the low/high cut of finite Antihydra survival. -/
theorem rank_zmod_two (k : ℕ) (hk : 2 ≤ k) (he : Even k) :
    Nat.choose k (k/2) ≤ k * (M (ZMod 2) k).rank := by
  have h : 2 * (k/2) = k := by obtain ⟨m, hm⟩ := he; omega
  exact (selected_card k hk h).trans (Nat.mul_le_mul_left k (mod_two_rank k h))

/-- The same bound for the rank of the zero-one matrix over the rationals. -/
theorem rank_rat (k : ℕ) (hk : 2 ≤ k) (he : Even k) :
    Nat.choose k (k/2) ≤ k * (M ℚ k).rank := by
  have h : 2 * (k/2) = k := by obtain ⟨m, hm⟩ := he; omega
  exact (selected_card k hk h).trans (Nat.mul_le_mul_left k (rational_rank k h))

open Classical in
/-- The residual-function counts for low bits first (rows) and high bits first (columns)
each bound the rank over any field. -/
theorem rank_le_residual_counts (K : Type*) [Field K] (k : ℕ) :
    (M K k).rank ≤ Fintype.card (Set.range (M K k).row) ∧
      (M K k).rank ≤ Fintype.card (Set.range (M K k).col) := by
  constructor
  · rw [← Matrix.rank_transpose (M K k)]
    exact rank_le_distinct_columns (M K k).transpose
  · exact rank_le_distinct_columns (M K k)

open Classical in
/-- The four claims in this entry, grouped to give the challenge a single proof hole. -/
structure Statements : Prop where
  translates_independent : ∀ {ι : Type*} (h : ℕ) (f : ZMod (2 ^ (h + 1)) → ZMod 2)
      (_ : ∃ z, f (z + (2 ^ h : ℕ)) ≠ f z) (s : ι ↪ Fin (2 ^ h)),
      LinearIndependent (ZMod 2) (fun i => fun z => f (z + ((s i).val : ℕ)))
  rank_zmod_two : ∀ (k : ℕ), 2 ≤ k → Even k →
      Nat.choose k (k/2) ≤ k * (M (ZMod 2) k).rank
  rank_rat : ∀ (k : ℕ), 2 ≤ k → Even k →
      Nat.choose k (k/2) ≤ k * (M ℚ k).rank
  rank_le_residual_counts : ∀ (K : Type*) [Field K] (k : ℕ),
      (M K k).rank ≤ Fintype.card (Set.range (M K k).row) ∧
      (M K k).rank ≤ Fintype.card (Set.range (M K k).col)

/-- The complete rank and residual-count statement. -/
theorem all_claims : Statements := ⟨translates_independent, rank_zmod_two, rank_rat, rank_le_residual_counts⟩

end AntihydraRank
