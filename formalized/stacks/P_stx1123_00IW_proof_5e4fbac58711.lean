module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 00IW", "url": "https://stacks.math.columbia.edu/tag/00IW"}
Model: gpt-6-luna
Run ID: chunk-1124-084435-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o9bucght.lean"], "exit": 0}, "proof_sha256": "5e4fbac587111ca9a5a2f5976fd4dd9a607fe8b375cb76e57ac0c1efdf198597", "stored_at": "2026-11-24T15:00:53+00:00"}
-/

public section

/--
Let $R$ be a local ring with maximal ideal $\mathfrak m$.
If $M$ is an $R$-module and $\mathfrak m^n M \not = 0$ for all $n \geq 0$,
then $\text{length}_R(M) = \infty$. In other words, if $M$
has finite length then $\mathfrak m^nM = 0$ for some $n$.

Citation: {"source": "Stacks Project, Tag 00IW", "url": "https://stacks.math.columbia.edu/tag/00IW", "license": "GFDL-1.2"}
-/
theorem stx1123_00IW_fb0df1629c : ∀ (R : Type*) [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M],
    (∀ n : ℕ, (IsLocalRing.maximalIdeal R ^ n) • (⊤ : Submodule R M) ≠ ⊥) →
      Module.length R M = ⊤ := by
  intro R _ _ M _ _ h
  by_contra hlen
  have hfin : IsFiniteLength R M := Module.length_ne_top_iff.mp hlen
  have hprops := (isFiniteLength_iff_isNoetherian_isArtinian (R := R) (M := M)).mp hfin
  let I : Ideal R := IsLocalRing.maximalIdeal R
  let f : ℕ →o (Submodule R M)ᵒᵈ := {
    toFun := fun n => I ^ n • (⊤ : Submodule R M)
    monotone' := by
      intro a b hab
      change I ^ b • (⊤ : Submodule R M) ≤ I ^ a • ⊤
      exact Submodule.pow_smul_top_le I M hab
  }
  obtain ⟨n, hn⟩ := @IsArtinian.monotone_stabilizes R M _ _ _ hprops.2 f
  let N : Submodule R M := I ^ n • (⊤ : Submodule R M)
  have hstab := hn (n + 1) (Nat.le_succ n)
  change I ^ n • (⊤ : Submodule R M) = I ^ (n + 1) • ⊤ at hstab
  have hNsmul : N = I • N := by
    change I ^ n • (⊤ : Submodule R M) = I • (I ^ n • ⊤)
    rw [← Submodule.mul_smul, ← pow_succ']
    exact hstab
  have htopNoeth : IsNoetherian R (⊤ : Submodule R M) :=
    (isNoetherian_top_iff (R := R) (M := M)).2 hprops.1
  have hNfg : N.FG :=
    @Submodule.FG.of_le_of_isNoetherian R M _ _ _ N ⊤ htopNoeth (le_top : N ≤ ⊤)
  have hrad : I ≤ Ring.jacobson R := by
    dsimp [I]
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hNbot : N = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson I N hNfg hNsmul.le hrad
  exact h n (by simpa [N] using hNbot)
