/-
Copyright (c) 2026 Bryan Ehrlich.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Rank of the Antihydra survival matrix -/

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
theorem all_claims : Statements := by
  sorry

/-- For a sequence on `ZMod (2^(h+1))` that changes under a half-period shift,
any distinct shifts less than the half period give linearly independent translates. -/
theorem translates_independent {ι : Type*} (h : ℕ) (f : ZMod (2 ^ (h + 1)) → ZMod 2)
    (hf : ∃ z, f (z + (2 ^ h : ℕ)) ≠ f z)
    (s : ι ↪ Fin (2 ^ h)) :
    LinearIndependent (ZMod 2) (fun i => fun z => f (z + ((s i).val : ℕ))) :=
  all_claims.{_, 0}.translates_independent h f hf s

/-- The binary rank bound for the low/high cut of finite Antihydra survival. -/
theorem rank_zmod_two (k : ℕ) (hk : 2 ≤ k) (he : Even k) :
    Nat.choose k (k/2) ≤ k * (M (ZMod 2) k).rank :=
  all_claims.{0, 0}.rank_zmod_two k hk he

/-- The same bound for the rank of the zero-one matrix over the rationals. -/
theorem rank_rat (k : ℕ) (hk : 2 ≤ k) (he : Even k) :
    Nat.choose k (k/2) ≤ k * (M ℚ k).rank :=
  all_claims.{0, 0}.rank_rat k hk he

open Classical in
/-- The residual-function counts for low bits first (rows) and high bits first (columns)
each bound the rank over any field. -/
theorem rank_le_residual_counts (K : Type*) [Field K] (k : ℕ) :
    (M K k).rank ≤ Fintype.card (Set.range (M K k).row) ∧
      (M K k).rank ≤ Fintype.card (Set.range (M K k).col) :=
  all_claims.{0, _}.rank_le_residual_counts K k

end AntihydraRank
