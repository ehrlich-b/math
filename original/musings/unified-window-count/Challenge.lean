module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Factorization.Divisors

@[expose] public section

namespace Unified

/-- The coefficient on the quotient is positive on each live row. -/
inductive Row where
  | halt
  | constant (offset : ℕ)
  | live (coefficient offset : ℕ) (positive : 0 < coefficient)
  deriving DecidableEq, Repr

structure Table where
  modulus : ℕ
  modulus_pos : 0 < modulus
  rows : Fin modulus → Row

def Table.row (F : Table) (x : ℕ) : Row :=
  F.rows ⟨x % F.modulus, Nat.mod_lt _ F.modulus_pos⟩

def Table.step (F : Table) (x : ℕ) : Option ℕ :=
  match F.row x with
  | .halt => none
  | .constant c => some c
  | .live a c _ => some (a * (x / F.modulus) + c)

/-- Time zero exists, including on a halting row. An attempted step on that row
has no successor, so later orbit values are absent. -/
def Table.orbit (F : Table) : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | t + 1, x => (F.step x).bind (F.orbit t)

def OrbitValue (F : Table) (x t z : ℕ) : Prop :=
  F.orbit t x = some z

def inWindow (A B x : ℕ) : Bool :=
  decide (A ≤ x ∧ x ≤ B)

def accepted (F : Table) (byTime : Bool) (A B : ℕ) : ℕ → ℕ → Bool
  | 0, x => inWindow A B x
  | t + 1, x => (byTime && inWindow A B x) ||
      (F.step x).any (accepted F byTime A B t)

/-- A visit to the closed target at a specified time. -/
def ReachesAt (F : Table) (x t A B : ℕ) : Prop :=
  ∃ z, OrbitValue F x t z ∧ A ≤ z ∧ z ≤ B

/-- A visit with no earlier visit. -/
def FirstVisit (F : Table) (x t A B : ℕ) : Prop :=
  ReachesAt F x t A B ∧ ∀ j < t, ¬ ReachesAt F x j A B

/-- The first visit exists and is no later than the deadline. -/
def HitsBy (F : Table) (x T A B : ℕ) : Prop :=
  ∃ t ≤ T, FirstVisit F x t A B

/-- The least nonnegative parameter satisfying `z ≤ a*h+c`, for `a > 0`. -/
def cut (a c z : ℕ) : ℕ :=
  (z - c + (a - 1)) / a

structure Interval where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

def Interval.width (I : Interval) : ℕ := I.hi - I.lo

def Interval.pull (I : Interval) (a c : ℕ) : Interval :=
  ⟨cut a c I.lo, cut a c I.hi⟩

def Interval.overlap (I J : Interval) : Interval :=
  ⟨max I.lo J.lo, min I.hi J.hi⟩

def Interval.remove (I J : Interval) : List Interval :=
  if J.lo < J.hi then
    [⟨I.lo, min I.hi J.lo⟩, ⟨max I.lo J.hi, I.hi⟩]
  else [I]

/-- The present value on the class is `M * numerator * h + value`. -/
structure Cursor where
  numerator : ℕ
  value : ℕ
  positive : 0 < numerator
  deriving DecidableEq, Repr

def Cursor.scale (F : Table) (p : Cursor) : ℕ :=
  F.modulus * p.numerator

def Cursor.eval (F : Table) (p : Cursor) (h : ℕ) : ℕ :=
  p.scale F * h + p.value

inductive Jump where
  | halt
  | constant (value : ℕ)
  | live (radix stride : ℕ) (next : Cursor)
  deriving Repr

/-- Cancel the gcd in `a * P / M`. The remaining denominator is the
number of new digits and the remaining numerator is the new `P`. -/
def Table.jump (F : Table) (p : Cursor) : Jump :=
  match F.row p.value with
  | .halt => .halt
  | .constant c => .constant c
  | .live a c ha =>
    let n := a * p.numerator
    let d := n.gcd F.modulus
    .live (F.modulus / d) n
      ⟨n / d, a * (p.value / F.modulus) + c,
        Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos ha p.positive) (Nat.gcd_dvd_left ..))
          (Nat.gcd_pos_of_pos_right _ F.modulus_pos)⟩

/-- After consuming the prefix, the seed is `M * period * h + u`.
The low prefix `u` can be forgotten once its representative and cuts are known. -/
structure State where
  cursor : Cursor
  period : ℕ
  interval : Interval
  deriving DecidableEq, Repr

abbrev Entry := State × ℕ

def State.key (s : State) : List ℕ :=
  [s.period, s.cursor.numerator, s.cursor.value, s.interval.lo, s.interval.hi]

def entryLE (e f : Entry) : Bool := compare e.1.key f.1.key != .gt

def mergeAdjacent (e : Entry) : List Entry → List Entry
  | [] => [e]
  | f :: fs =>
    if e.1 = f.1 then mergeAdjacent (f.1, e.2 + f.2) fs
    else e :: mergeAdjacent f fs

/-- Sorting brings equal keys together before their weights are added. -/
def merge (xs : List Entry) : List Entry :=
  match xs.mergeSort entryLE with
  | [] => []
  | e :: es => mergeAdjacent e es

def packet (s : State) (w : ℕ) : List Entry :=
  if s.interval.lo < s.interval.hi then [(s, w)] else []

def initialEntries (F : Table) (L U : ℕ) : List Entry :=
  (List.range F.modulus).flatMap fun r =>
    packet ⟨⟨1, r, by decide⟩, 1, (⟨L, U + 1⟩ : Interval).pull F.modulus r⟩ 1

def forward (F : Table) (byTime : Bool) (A B t : ℕ) (s : State) (w : ℕ) :
    ℕ × List Entry :=
  let p := s.cursor
  let J := (⟨A, B + 1⟩ : Interval).pull (p.scale F) p.value
  if t = 0 then (w * (s.interval.overlap J).width, []) else
    let hits := if byTime then (s.interval.overlap J).width else 0
    let survivors := if byTime then s.interval.remove J else [s.interval]
    match F.jump p with
    | .halt => (w * hits, [])
    | .constant c =>
      let count := if accepted F byTime A B (t - 1) c then
        (survivors.map Interval.width).sum else 0
      (w * (hits + count), [])
    | .live g a q =>
      (w * hits, survivors.flatMap fun I => (List.range g).flatMap fun v =>
        packet ⟨{q with value := q.value + a * v}, s.period * g, I.pull g v⟩ w)

def layer (F : Table) (byTime : Bool) (A B t : ℕ) (xs : List Entry) : ℕ × List Entry :=
  let ys := xs.map fun (s, w) => forward F byTime A B t s w
  ((ys.map Prod.fst).sum, merge (ys.flatMap Prod.snd))

def countFrom (F : Table) (byTime : Bool) (A B : ℕ) :
    ℕ → List Entry → ℕ
  | 0, xs => (layer F byTime A B 0 xs).1
  | t + 1, xs =>
    let (hits, next) := layer F byTime A B (t + 1) xs
    hits + countFrom F byTime A B t next

def exactCount (F : Table) (L U T A B : ℕ) : ℕ :=
  countFrom F false A B T (initialEntries F L U)

def byTimeCount (F : Table) (L U T A B : ℕ) : ℕ :=
  countFrom F true A B T (initialEntries F L U)

def Row.offset : Row → ℕ
  | .halt => 0
  | .constant c | .live _ c _ => c

def Row.coefficient : Row → ℕ
  | .halt | .constant _ => 1
  | .live a _ _ => a

/-- A common upper bound for the positive part of the affine offsets
`c - (a/M)*r`. The negative part only decreases the representative. -/
def Table.maxOffset (F : Table) : ℕ :=
  Finset.univ.sup (fun r => (F.rows r).offset)

/-- Every numerator and radix factor divides this fixed integer. -/
def Table.alphabet (F : Table) : ℕ :=
  F.modulus * ∏ r : Fin F.modulus, (F.rows r).coefficient

def bound (F : Table) (t : ℕ) : ℕ := F.modulus + t * F.maxOffset

/-- Follow a single step without consuming any digits. -/
def Table.advance (F : Table) (p : Cursor) : Option Cursor :=
  match F.jump p with
  | .live 1 _ q => some q
  | _ => none

/-- All attainable positive-slope prefixes, including those outside the windows. -/
def Table.prefixes (F : Table) : ℕ → List Cursor
  | 0 => (List.range F.modulus).map fun r => ⟨1, r, by decide⟩
  | t + 1 => (F.prefixes t).flatMap fun p =>
    match F.jump p with
    | .live g a q => (List.range g).map fun v => {q with value := q.value + a * v}
    | _ => []

/-- Maximum numerator immediately after a digit exposure by time `t`.
This quantity is used only in the bound. The counters do not compute it. -/
def Table.exposureLimit (F : Table) : ℕ → ℕ
  | 0 => 1
  | t + 1 => (F.prefixes t).foldl (fun R p =>
    match F.jump p with
    | .live g _ q => if 1 < g then max R q.numerator else R
    | _ => R) (F.exposureLimit t)

/-- The merged frontier after `elapsed` time layers in a run of horizon `T`.
Once the terminal layer is passed, the frontier stays empty. -/
def frontier (F : Table) (byTime : Bool) (L U T A B : ℕ) : ℕ → List Entry
  | 0 => initialEntries F L U
  | t + 1 => (layer F byTime A B (T - t) (frontier F byTime L U T A B t)).2

/-- Distinct keys in the stored frontier, with multiplicity ignored. -/
def stateKeys (F : Table) (byTime : Bool) (L U T A B elapsed : ℕ) : Finset State :=
  ((frontier F byTime L U T A B elapsed).map Prod.fst).toFinset

/-- The exponent in the divisor-count bound is fixed by the table. -/
def scaleLimit (F : Table) (t : ℕ) : ℕ :=
  (t * F.alphabet + 1) ^ F.alphabet.primeFactors.card

def stateLimit (F : Table) (t : ℕ) : ℕ :=
  (t + 1) * F.exposureLimit t * bound F t * scaleLimit F t ^ 2 *
    (4 * scaleLimit F t * (t * F.maxOffset + 2)) ^ 2

end Unified

namespace Unified

/-- The reciprocal class includes slope one via `d = 1`. -/
def Reciprocal (F : Table) : Prop :=
  ∀ r a c ha, F.rows r = .live a c ha → a ∣ F.modulus

/-- Row slopes are integer powers of base `b`, with absolute exponent at most `K`. -/
def OneBase (F : Table) (b K : ℕ) : Prop :=
  ∀ r a c ha, F.rows r = .live a c ha →
    ∃ k ≤ K, a = F.modulus * b ^ k ∨ a * b ^ k = F.modulus

def oneBaseLimit (F : Table) (K t : ℕ) : ℕ :=
  (t + 1) * (t * K + 1) * bound F t *
    (4 * (2 * (t * K) + 1) * (t * F.maxOffset + 2)) ^ 2

end Unified

namespace Unified

open scoped Classical in
theorem windowCounting (F : Table) (L U T A B : ℕ) :
    exactCount F L U T A B =
      ((Finset.Icc L U).filter fun x => ReachesAt F x T A B).card ∧
    byTimeCount F L U T A B =
      ((Finset.Icc L U).filter fun x => HitsBy F x T A B).card ∧
    (∀ byTime t, (stateKeys F byTime L U T A B t).card ≤ stateLimit F t) ∧
    (Reciprocal F → ∀ t, F.exposureLimit t = 1 ∧
      ∀ p ∈ F.prefixes t, p.numerator = 1) ∧
    (∀ b K, 2 ≤ b → OneBase F b K → ∀ t,
      F.exposureLimit t = 1 ∧ ∀ byTime,
        (stateKeys F byTime L U T A B t).card ≤ oneBaseLimit F K t) := by
  sorry

end Unified
