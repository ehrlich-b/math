module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Relative Prime Modulo Tensor is Zero\"", "url": "https://proofwiki.org/wiki/Relative_Prime_Modulo_Tensor_is_Zero"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o4k6ssv9.lean"], "exit": 0}, "proof_sha256": "3081779e44734839ab604ac1772f0f3abfa661439914db5c83c068cccff48b52", "stored_at": "2026-11-24T14:00:23+00:00"}
-/

public section

/--
Let $p \in \Z_{>0}$ and $q \in \Z_{>0}$ be [[Definition:Strictly Positive Integer|positive]] [[Definition:Coprime Integers|coprime integers]].
Let [[Definition:Ring of Integers Modulo m|$\Z / p \Z$]] and $\Z / q \Z$ be $\Z$-[[Definition:Module|modules]].
{{explain|It is not a good idea to use the same notation for both a ring and a module. Either $\Z / p \Z$ is a ring or it is a module. Please consider taking the advice in the explain template at the bottom of this page.}}
Then:
:$\Z / p \Z \otimes_\Z \Z / q\Z = 0$
where $\otimes_\Z$ denotes [[Definition:Tensor Product of Modules|tensor product]] over integers.

Citation: {"source": "ProofWiki, \"Relative Prime Modulo Tensor is Zero\"", "url": "https://proofwiki.org/wiki/Relative_Prime_Modulo_Tensor_is_Zero", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11299_f890600c18 : ∀ p q : ℕ, 0 < p → 0 < q → Nat.Coprime p q → Subsingleton (TensorProduct ℤ (ZMod p) (ZMod q)) := by
  intro p q _ _ hcop
  have hbez : (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q = 1 := by
    calc
      _ = (Nat.gcd p q : ℤ) := (Nat.gcd_eq_gcd_ab p q).symm
      _ = 1 := by exact_mod_cast hcop.gcd_eq_one
  have hkillp : ∀ x : ZMod p, (p : ℤ) • x = 0 := by
    intro x
    rw [← Int.cast_smul_eq_zsmul (R := ZMod p) (p : ℤ) x]
    simp
  have hkillq : ∀ y : ZMod q, (q : ℤ) • y = 0 := by
    intro y
    rw [← Int.cast_smul_eq_zsmul (R := ZMod q) (q : ℤ) y]
    simp
  have hzero : ∀ z : TensorProduct ℤ (ZMod p) (ZMod q), z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
        have hpz : (p : ℤ) • (x ⊗ₜ[ℤ] y : TensorProduct ℤ (ZMod p) (ZMod q)) = 0 := by
          rw [TensorProduct.smul_tmul', hkillp x, TensorProduct.zero_tmul]
        have hqz : (q : ℤ) • (x ⊗ₜ[ℤ] y : TensorProduct ℤ (ZMod p) (ZMod q)) = 0 := by
          rw [← TensorProduct.tmul_smul, hkillq y, TensorProduct.tmul_zero]
        calc
          x ⊗ₜ[ℤ] y = (1 : ℤ) • (x ⊗ₜ[ℤ] y) := (one_smul _ _).symm
          _ = ((p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q) • (x ⊗ₜ[ℤ] y) := by
            rw [hbez]
          _ = 0 := by
            rw [add_smul]
            have h₁ : ((p : ℤ) * Nat.gcdA p q) • (x ⊗ₜ[ℤ] y) = 0 := by
              rw [mul_comm (p : ℤ) (Nat.gcdA p q), mul_smul, hpz, smul_zero]
            have h₂ : ((q : ℤ) * Nat.gcdB p q) • (x ⊗ₜ[ℤ] y) = 0 := by
              rw [mul_comm (q : ℤ) (Nat.gcdB p q), mul_smul, hqz, smul_zero]
            rw [h₁, h₂]
            simp
    | add x y hx hy => simp [hx, hy]
  exact ⟨fun x y => by rw [hzero x, hzero y]⟩
