module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ring Without Unity may have Quotient Ring with Unity\"", "url": "https://proofwiki.org/wiki/Ring_Without_Unity_may_have_Quotient_Ring_with_Unity"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-q66xvkfh.lean"], "exit": 0}, "proof_sha256": "ea5009404e66c756ccaaa3a3da0685a3d271955e43c78f2994ef2c7d336b1338", "stored_at": "2026-11-24T12:00:41+00:00"}
-/

public section

/--
Let $\struct {R, +, \circ}$ be a [[Definition:Ring (Abstract Algebra)|ring]].
Let $I$ be an [[Definition:Ideal of Ring|ideal]] of $R$.
Let $\struct {R / I, +, \circ}$ be the associated [[Definition:Quotient Ring|quotient ring]].
Then $\struct {R / I, +, \circ}$ may have a [[Definition:Unity of Ring|unity]] even if $\struct {R, +, \circ}$ has not.

Citation: {"source": "ProofWiki, \"Ring Without Unity may have Quotient Ring with Unity\"", "url": "https://proofwiki.org/wiki/Ring_Without_Unity_may_have_Quotient_Ring_with_Unity", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6310_fba25a61c4 : ∃ (R : Type*) (inst : NonUnitalRing R),
  letI : NonUnitalRing R := inst
  ∃ (I : AddSubgroup R),
    (∀ i ∈ I, ∀ r : R, r * i ∈ I ∧ i * r ∈ I) ∧
    (¬ ∃ e : R, (∀ x : R, e * x = x) ∧ (∀ x : R, x * e = x)) ∧
    ∃ e : R, ∀ x : R, e * x - x ∈ I ∧ x * e - x ∈ I := by
  refine ⟨ULift (↥(Ideal.span ({2} : Set ℤ))), inferInstance, ?_⟩
  let S := ↥(Ideal.span ({2} : Set ℤ))
  let R := ULift S
  let f : R →+ S := {
    toFun := ULift.down
    map_zero' := rfl
    map_add' := by
      intro x y
      rfl
  }
  let I : AddSubgroup R :=
    (Ideal.span ({6} : Set ℤ)).toAddSubgroup.comap
      ((Ideal.span ({2} : Set ℤ)).subtype.toAddMonoidHom.comp f)
  refine ⟨I, ?_⟩
  refine ⟨?_, ?_⟩
  · intro i hi r
    change (i.down : ℤ) ∈ Ideal.span ({6} : Set ℤ) at hi
    constructor
    · change (r.down : ℤ) * (i.down : ℤ) ∈ Ideal.span ({6} : Set ℤ)
      exact (Ideal.span ({6} : Set ℤ)).mul_mem_left (r.down : ℤ) hi
    · change (i.down : ℤ) * (r.down : ℤ) ∈ Ideal.span ({6} : Set ℤ)
      rw [mul_comm]
      exact (Ideal.span ({6} : Set ℤ)).mul_mem_left (r.down : ℤ) hi
  · refine ⟨?_, ?_⟩
    · rintro ⟨e, he⟩
      have h := congrArg (fun y : R => (y.down : ℤ)) (he.1 (ULift.up ⟨2, by norm_num [Ideal.mem_span_singleton]⟩))
      have hv : (e.down : ℤ) = 1 := by
        have h' : (e.down : ℤ) * 2 = 2 := by
          change (e.down : ℤ) * 2 = 2 at h
          exact h
        nlinarith
      have hm : (e.down : ℤ) ∈ Ideal.span ({2} : Set ℤ) := e.down.property
      rw [hv] at hm
      norm_num [Ideal.mem_span_singleton] at hm
    · refine ⟨ULift.up ⟨4, by norm_num [Ideal.mem_span_singleton]⟩, ?_⟩
      intro x
      have hx : (x.down : ℤ) ∈ Ideal.span ({2} : Set ℤ) := x.down.property
      rcases Ideal.mem_span_singleton'.mp hx with ⟨a, ha⟩
      have hmem : (3 : ℤ) * (x.down : ℤ) ∈ Ideal.span ({6} : Set ℤ) := by
        exact Ideal.mem_span_singleton'.2 ⟨a, by rw [← ha]; ring⟩
      constructor
      · change 4 * (x.down : ℤ) - (x.down : ℤ) ∈ Ideal.span ({6} : Set ℤ)
        convert hmem using 1; ring
      · change (x.down : ℤ) * 4 - (x.down : ℤ) ∈ Ideal.span ({6} : Set ℤ)
        convert hmem using 1; ring
