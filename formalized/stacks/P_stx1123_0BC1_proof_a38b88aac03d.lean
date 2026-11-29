module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0BC1", "url": "https://stacks.math.columbia.edu/tag/0BC1"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-gd0x3zvq.lean"], "exit": 0}, "proof_sha256": "a38b88aac03d5fdf0323625fd1e5775d92f0a7804db463763f75ee73257ea30f", "stored_at": "2026-11-24T16:01:15+00:00"}
-/

public section

/--
A polynomial ring over a UFD is a UFD. In particular, if $k$ is a field,
then $k[x_1, \ldots, x_n]$ is a UFD.

Citation: {"source": "Stacks Project, Tag 0BC1", "url": "https://stacks.math.columbia.edu/tag/0BC1", "license": "GFDL-1.2"}
-/
theorem stx1123_0BC1_e20b0f5437 : (∀ (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R], UniqueFactorizationMonoid (Polynomial R)) ∧ (∀ (k : Type*) [Field k] (n : ℕ), UniqueFactorizationMonoid (MvPolynomial (Fin n) k)) := by
  constructor <;> intros <;> infer_instance
