module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0233", "url": "https://stacks.math.columbia.edu/tag/0233"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-t7ogtzez.lean"], "exit": 0}, "proof_sha256": "47f4ccd1347b8dc1833eca4223f02618116d86dd98f028b3fbefe02946ad28db", "stored_at": "2026-11-24T15:01:14+00:00"}
-/

public section

/--
Given an equivalence relation $j : R \to U \times_S U$ over $S$
there is a unique way to extend it to a groupoid
$(U, R, s, t, c)$ over $S$.

Citation: {"source": "Stacks Project, Tag 0233", "url": "https://stacks.math.columbia.edu/tag/0233", "license": "GFDL-1.2"}
-/
theorem stx1123_0233_b262b3b977 : ∀ (S : Type _) (U : Type _) (R : Type _) (π : U → S) (j : R → {p : U × U // π p.1 = π p.2}), Function.Injective j → (∀ u : U, ∃ r : R, (j r).val.1 = u ∧ (j r).val.2 = u) → (∀ r : R, ∃ q : R, (j q).val.1 = (j r).val.2 ∧ (j q).val.2 = (j r).val.1) → (∀ r q : R, (j r).val.2 = (j q).val.1 → ∃ w : R, (j w).val.1 = (j r).val.1 ∧ (j w).val.2 = (j q).val.2) → ∃! ext : (∀ u : U, {r : R // (j r).val.1 = u ∧ (j r).val.2 = u}) × (∀ r : R, {q : R // (j q).val.1 = (j r).val.2 ∧ (j q).val.2 = (j r).val.1}) × (∀ r q : R, (j r).val.2 = (j q).val.1 → {w : R // (j w).val.1 = (j r).val.1 ∧ (j w).val.2 = (j q).val.2}), (∀ r : R, (ext.2.2 (ext.1 ((j r).val.1)).val r ((ext.1 ((j r).val.1)).property.2)).val = r) ∧ (∀ r : R, (ext.2.2 r (ext.1 ((j r).val.2)).val ((ext.1 ((j r).val.2)).property.1.symm)).val = r) ∧ (∀ (r q w : R) (h₁ : (j r).val.2 = (j q).val.1) (h₂ : (j q).val.2 = (j w).val.1), (ext.2.2 (ext.2.2 r q h₁).val w (Eq.trans (ext.2.2 r q h₁).property.2 h₂)).val = (ext.2.2 r (ext.2.2 q w h₂).val (Eq.trans h₁ (ext.2.2 q w h₂).property.1.symm)).val) ∧ (∀ r : R, (ext.2.2 r (ext.2.1 r).val ((ext.2.1 r).property.1.symm)).val = (ext.1 ((j r).val.1)).val) ∧ (∀ r : R, (ext.2.2 (ext.2.1 r).val r ((ext.2.1 r).property.2)).val = (ext.1 ((j r).val.2)).val) := by
  intro S U R π j hj hId hInv hComp
  classical
  have eqR {a b : R}
      (h₁ : (j a).val.1 = (j b).val.1)
      (h₂ : (j a).val.2 = (j b).val.2) : a = b := by
    apply hj
    apply Subtype.ext
    exact Prod.ext h₁ h₂
  let ident : ∀ u : U, {r : R // (j r).val.1 = u ∧ (j r).val.2 = u} :=
    fun u => ⟨Classical.choose (hId u), Classical.choose_spec (hId u)⟩
  let inverse : ∀ r : R, {q : R // (j q).val.1 = (j r).val.2 ∧ (j q).val.2 = (j r).val.1} :=
    fun r => ⟨Classical.choose (hInv r), Classical.choose_spec (hInv r)⟩
  let compose : ∀ r q : R, (j r).val.2 = (j q).val.1 →
      {w : R // (j w).val.1 = (j r).val.1 ∧ (j w).val.2 = (j q).val.2} :=
    fun r q h => ⟨Classical.choose (hComp r q h), Classical.choose_spec (hComp r q h)⟩
  refine ⟨(ident, (inverse, compose)), ?_, ?_⟩
  · constructor
    · intro r
      apply eqR
      · exact (compose (ident ((j r).val.1)).val r ((ident ((j r).val.1)).property.2)).property.1.trans
          (ident ((j r).val.1)).property.1
      · exact (compose (ident ((j r).val.1)).val r ((ident ((j r).val.1)).property.2)).property.2
    · constructor
      · intro r
        apply eqR
        · exact (compose r (ident ((j r).val.2)).val ((ident ((j r).val.2)).property.1.symm)).property.1
        · exact ((compose r (ident ((j r).val.2)).val ((ident ((j r).val.2)).property.1.symm)).property.2).trans
            (ident ((j r).val.2)).property.2
      · constructor
        · intro r q w h₁ h₂
          apply eqR
          · exact ((compose (compose r q h₁).val w
              (Eq.trans (compose r q h₁).property.2 h₂)).property.1.trans
              (compose r q h₁).property.1).trans
              ((compose r (compose q w h₂).val
                (Eq.trans h₁ (compose q w h₂).property.1.symm)).property.1.symm)
          · exact ((compose (compose r q h₁).val w
              (Eq.trans (compose r q h₁).property.2 h₂)).property.2.trans
              ((compose q w h₂).property.2).symm).trans
              ((compose r (compose q w h₂).val
                (Eq.trans h₁ (compose q w h₂).property.1.symm)).property.2).symm
        · constructor
          · intro r
            apply eqR
            · exact (compose r (inverse r).val ((inverse r).property.1.symm)).property.1.trans
                ((ident ((j r).val.1)).property.1).symm
            · exact ((compose r (inverse r).val ((inverse r).property.1.symm)).property.2.trans
                (inverse r).property.2).trans ((ident ((j r).val.1)).property.2).symm
          · intro r
            apply eqR
            · exact ((compose (inverse r).val r ((inverse r).property.2)).property.1.trans
                (inverse r).property.1).trans ((ident ((j r).val.2)).property.1).symm
            · exact (compose (inverse r).val r ((inverse r).property.2)).property.2.trans
                ((ident ((j r).val.2)).property.2).symm
  · intro ext hExt
    rcases ext with ⟨extId, extRest⟩
    rcases extRest with ⟨extInv, extComp⟩
    have idEq : extId = ident := by
      funext u
      apply Subtype.ext
      apply eqR
      · exact (extId u).property.1.trans (ident u).property.1.symm
      · exact (extId u).property.2.trans (ident u).property.2.symm
    have invEq : extInv = inverse := by
      funext r
      apply Subtype.ext
      apply eqR
      · exact (extInv r).property.1.trans (inverse r).property.1.symm
      · exact (extInv r).property.2.trans (inverse r).property.2.symm
    have compEq : extComp = compose := by
      funext r q h
      apply Subtype.ext
      apply eqR
      · exact (extComp r q h).property.1.trans (compose r q h).property.1.symm
      · exact (extComp r q h).property.2.trans (compose r q h).property.2.symm
    exact Prod.ext idEq (Prod.ext invEq compEq)
