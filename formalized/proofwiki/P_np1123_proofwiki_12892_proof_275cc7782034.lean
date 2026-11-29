module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Even Order Group has Odd Number of Order 2 Elements\"", "url": "https://proofwiki.org/wiki/Even_Order_Group_has_Odd_Number_of_Order_2_Elements"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3x8l5b3x.lean"], "exit": 0}, "proof_sha256": "275cc77820341605eef88b2ab112c2475689e283a7a8bb9febf2b3165e9970dd", "stored_at": "2026-11-24T16:01:10+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Group|group]] whose [[Definition:Identity Element|identity]] is $e$.
Let $G$ be of even [[Definition:Order of Structure|order]].
Then $G$ has an [[Definition:Odd Integer|odd number]] of [[Definition:Element|elements]] of [[Definition:Order of Group Element|order $2$]].

Citation: {"source": "ProofWiki, \"Even Order Group has Odd Number of Order 2 Elements\"", "url": "https://proofwiki.org/wiki/Even_Order_Group_has_Odd_Number_of_Order_2_Elements", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12892_9f07850dc3 : ∀ (G : Type*) [Group G] [Fintype G], Even (Fintype.card G) → Odd (Fintype.card {x : G // orderOf x = 2}) := by
  intro G _ _ hG
  classical
  let f : G → G := fun x => x⁻¹
  let σ : Equiv.Perm G := Function.Involutive.toPerm f (by
    intro x
    simp [f])
  have hprime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hiter : f^[2 ^ 1] = id := by
    funext x
    simp [f, Function.iterate_succ_apply]
  have hmod := @Equiv.Perm.card_fixedPoints_modEq G (inferInstance : Fintype G)
    (inferInstance : DecidableEq G) f 2 1 hprime hiter
  have hfixedEven : Even (Fintype.card (Function.fixedPoints σ)) := by
    apply even_iff_two_dvd.mpr
    exact Nat.modEq_zero_iff_dvd.mp <| hmod.symm.trans <|
      Nat.modEq_zero_iff_dvd.mpr (even_iff_two_dvd.mp hG)
  have hself (x : G) (hx : x⁻¹ = x) : x = 1 ∨ orderOf x = 2 := by
    by_cases h1 : x = 1
    · exact Or.inl h1
    · right
      apply orderOf_eq_prime
      · simpa [pow_two] using inv_eq_iff_mul_eq_one.mp hx
      · exact h1
  let eto : Option {x : G // orderOf x = 2} → Function.fixedPoints σ := fun o => match o with
    | none => ⟨1, by change f 1 = 1; simp [f]⟩
    | some x => ⟨x.1, by change f x.1 = x.1; exact inv_eq_self_of_orderOf_eq_two x.2⟩
  let einv : Function.fixedPoints σ → Option {x : G // orderOf x = 2} := fun y =>
    if hy : y.1 = 1 then none
    else some ⟨y.1, (hself y.1 (by
      have hh := y.property
      change f y.1 = y.1 at hh
      simpa [f] using hh)).resolve_left hy⟩
  let e : Option {x : G // orderOf x = 2} ≃ Function.fixedPoints σ := {
    toFun := eto
    invFun := einv
    left_inv := by
      intro o
      cases o with
      | none => simp [einv, eto]
      | some x =>
          have hx : x.1 ≠ 1 := by
            intro h
            have hx2 := x.property
            rw [h, orderOf_one] at hx2
            norm_num at hx2
          simp [einv, eto, hx]
    right_inv := by
      intro y
      by_cases hy : y.1 = 1
      · apply Subtype.ext
        simp [einv, eto, hy]
      · apply Subtype.ext
        simp [einv, eto, hy]
  }
  have hcard : Fintype.card (Function.fixedPoints σ) = Fintype.card {x : G // orderOf x = 2} + 1 := by
    calc
      _ = Fintype.card (Option {x : G // orderOf x = 2}) := Fintype.card_congr e.symm
      _ = _ := by simp
  have htarget : Even (Fintype.card {x : G // orderOf x = 2} + 1) := by
    rw [← hcard]
    exact hfixedEven
  rcases htarget with ⟨k, hk⟩
  refine ⟨k - 1, ?_⟩
  omega
