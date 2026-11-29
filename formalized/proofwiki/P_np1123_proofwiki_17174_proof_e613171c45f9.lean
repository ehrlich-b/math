module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Complete Factorizations of Proper Element in Principal Ideal Domain are Equivalent\"", "url": "https://proofwiki.org/wiki/Complete_Factorizations_of_Proper_Element_in_Principal_Ideal_Domain_are_Equivalent"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-lwufwa_a.lean"], "exit": 0}, "proof_sha256": "e613171c45f95dc46d068f9cadbfcd75d522aa79361eae0f5fe09c21d7d68edb", "stored_at": "2026-11-24T12:00:42+00:00"}
-/

public section

/--
Let $\struct {D, +, \circ}$ be a [[Definition:Principal Ideal Domain|principal ideal domain]].
Let $x \in D$ be a [[Definition:Proper Element of Ring|proper element]] of $D$.
Let there be two [[Definition:Complete Factorization|complete factorizations]] of $x$:
:$x = u_y \circ y_1 \circ y_2 \circ \cdots \circ y_m = F_1$
:$x = u_z \circ z_1 \circ z_2 \circ \cdots \circ z_n = F_2$
Then $F_1$ and $F_2$ are [[Definition:Equivalent Factorizations|equivalent]].

Citation: {"source": "ProofWiki, \"Complete Factorizations of Proper Element in Principal Ideal Domain are Equivalent\"", "url": "https://proofwiki.org/wiki/Complete_Factorizations_of_Proper_Element_in_Principal_Ideal_Domain_are_Equivalent", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17174_dd19bae1ac : ∀ (D : Type*) [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] (x : D), x ≠ 0 → ¬ IsUnit x → ∀ (uy uz : D) (ys zs : List D), IsUnit uy → IsUnit uz → (∀ y ∈ ys, Irreducible y) → (∀ z ∈ zs, Irreducible z) → x = uy * ys.prod → x = uz * zs.prod → List.Perm (ys.map Associates.mk) (zs.map Associates.mk) := by
  intro D hComm hDomain hPID x hx0 hxUnit uy uz ys zs huy huz hys hzs hxy hxz
  have hxys : Associated x ys.prod := by
    rw [hxy]
    exact associated_unit_mul_left ys.prod uy huy
  have hxzs : Associated x zs.prod := by
    rw [hxz]
    exact associated_unit_mul_left zs.prod uz huz
  have hprod := hxys.symm.trans hxzs
  have hrel : Multiset.Rel Associated (ys : Multiset D) (zs : Multiset D) := by
    apply UniqueFactorizationMonoid.factors_unique
    · intro y hy
      exact hys y (by simpa using hy)
    · intro z hz
      exact hzs z (by simpa using hz)
    · simpa using hprod
  have map_rel {s t : Multiset D} (h : Multiset.Rel Associated s t) :
      Multiset.map Associates.mk s = Multiset.map Associates.mk t := by
    induction h with
    | zero => rfl
    | cons hab h ih =>
      rw [Multiset.map_cons, Multiset.map_cons, ih,
        Associates.mk_eq_mk_iff_associated.mpr hab]
  have hmap := map_rel hrel
  apply Multiset.coe_eq_coe.mp
  simpa using hmap
