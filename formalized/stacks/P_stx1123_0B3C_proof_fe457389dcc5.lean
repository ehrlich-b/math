module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0B3C", "url": "https://stacks.math.columbia.edu/tag/0B3C"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-qb26p5ff.lean"], "exit": 0}, "proof_sha256": "fe457389dcc50683b5c8b049ab5e0fae9ae0d7659340f71aff66ce72d55e706c", "stored_at": "2026-11-24T12:00:45+00:00"}
-/

public section

/--
Let $X$ be a locally Noetherian scheme.
Then $X$ is regular if and only if $X$ has $(R_k)$ for all $k \geq 0$.

Citation: {"source": "Stacks Project, Tag 0B3C", "url": "https://stacks.math.columbia.edu/tag/0B3C", "license": "GFDL-1.2"}
-/
theorem stx1123_0B3C_7e47adfb38 : ∀ (X : AlgebraicGeometry.Scheme) [AlgebraicGeometry.IsLocallyNoetherian X], (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ↔ ∀ k : ℕ, ∀ x : X, ringKrullDim (X.presheaf.stalk x) ≤ k → IsRegularLocalRing (X.presheaf.stalk x) := by
  intro X inst
  constructor
  · intro h k x hk
    exact h x
  · intro h x
    have htop : ringKrullDim (X.presheaf.stalk x) < ⊤ := ringKrullDim_lt_top
    let k := ENat.toNat ((ringKrullDim (X.presheaf.stalk x)).unbotD 0)
    have hk : ringKrullDim (X.presheaf.stalk x) ≤ k := by
      dsimp [k]
      cases hd : ringKrullDim (X.presheaf.stalk x) with
      | bot => exact bot_le
      | coe d =>
        have hdtop : d ≠ ⊤ := by simpa [hd] using ne_of_lt htop
        exact WithBot.coe_le_coe.mpr (ENat.le_natCast_toNat_self_iff.mpr hdtop)
    exact h k x hk
