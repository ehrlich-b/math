module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0560", "url": "https://stacks.math.columbia.edu/tag/0560"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-0le_b3yj.lean"], "exit": 0}, "proof_sha256": "bd34f453f81db99efed33d335d80eaeb747145e20007fad68cfc662c38b4d369", "stored_at": "2026-11-24T15:01:21+00:00"}
-/

public section

/--
Let $R \to S$ be a ring map.
Let $M$ be an $S$-module.
If $M$ is finite as an $R$-module, then $M$ is finite as an $S$-module.

Citation: {"source": "Stacks Project, Tag 0560", "url": "https://stacks.math.columbia.edu/tag/0560", "license": "GFDL-1.2"}
-/
theorem stx1123_0560_c706c3fd6d : ∀ (R S M : Type*) [CommRing R] [CommRing S] [AddCommGroup M]
    [Algebra R S] [Module S M] [Module R M] [IsScalarTower R S M],
    Module.Finite R M → Module.Finite S M := by
  intro R S M _ _ _ _ _ _ _ h
  classical
  obtain ⟨s, hs⟩ := h.fg_top
  have hle : Submodule.span R (s : Set M) ≤
      (Submodule.span S (s : Set M)).restrictScalars R := by
    apply Submodule.span_le.2
    intro x hx
    exact Submodule.subset_span hx
  rw [hs] at hle
  have hspan : Submodule.span S (s : Set M) = ⊤ := by
    apply top_unique
    intro x hx
    exact hle (by simp)
  have hfg : (⊤ : Submodule S M).FG := ⟨s, hspan⟩
  have hfinite : Module.Finite S (⊤ : Submodule S M) := Module.Finite.iff_fg.mpr hfg
  exact Module.Finite.of_surjective (hM := hfinite) (σ := RingHom.id S)
    (Submodule.subtype (⊤ : Submodule S M))
    (by intro x; exact ⟨⟨x, trivial⟩, rfl⟩)
