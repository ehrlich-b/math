module

public import Unified.Classes
public import Unified.Arithmetic

public section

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
  exact ⟨exact_correct F L U T A B, byTime_correct F L U T A B,
    fun byTime t => state_count F byTime L U T A B t,
    fun H t => ⟨reciprocal_exposure F H t, fun _ hp => reciprocal_prefix F H t hp⟩,
    fun b K hb H t => ⟨one_base_exposure F b K hb H t,
      fun byTime => one_base_state_count F b K hb H byTime L U T A B t⟩⟩

end Unified
