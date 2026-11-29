module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 00G2", "url": "https://stacks.math.columbia.edu/tag/00G2"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-tpaijih1.lean"], "exit": 0}, "proof_sha256": "6a3c8bfabf6885e79ad79b4581288104000e0d2d40ddfe43632b5adb3e323b89", "stored_at": "2026-11-24T14:00:29+00:00"}
-/

public section

/--
Let $R$ be a ring. If every prime ideal of $R$ is the
intersection of the maximal ideals containing it,
then $R$ is Jacobson.

Citation: {"source": "Stacks Project, Tag 00G2", "url": "https://stacks.math.columbia.edu/tag/00G2", "license": "GFDL-1.2"}
-/
theorem stx1123_00G2_ea05a5a6b4 : ∀ (R : Type*) [CommRing R],
    (∀ p : Ideal R, p.IsPrime →
      p = ⨅ (m : Ideal R) (_ : m.IsMaximal) (_ : p ≤ m), m) →
    IsJacobsonRing R := by
  intro R _ h
  rw [isJacobsonRing_iff_prime_eq]
  intro p hp
  calc
    p.jacobson = ⨅ (m : Ideal R) (_ : m.IsMaximal) (_ : p ≤ m), m := by
      ext x
      simp [Ideal.jacobson]
      constructor <;> intro hx i hi hp <;> exact hx i (by assumption) (by assumption)
    _ = p := (h p hp).symm
