module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 05CB", "url": "https://stacks.math.columbia.edu/tag/05CB"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3w9ow2sw.lean"], "exit": 0}, "proof_sha256": "a6f6bbbd6767f035be4255cfeec6031ce0f6412b65b77db53c5312db1334019b", "stored_at": "2026-11-24T15:01:15+00:00"}
-/

public section

/--
Let $R$ be a ring. Let $M$ be an $R$-module. The map
$$
M
\longrightarrow
\prod\nolimits_{\mathfrak p \in \text{WeakAss}(M)} M_{\mathfrak p}
$$
is injective.

Citation: {"source": "Stacks Project, Tag 05CB", "url": "https://stacks.math.columbia.edu/tag/05CB", "license": "GFDL-1.2"}
-/
theorem stx1123_05CB_2933c290d8 : ∀ (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M],
  ∀ x y : M,
    (∀ p : Ideal R, p.IsPrime →
      (∃ z : M,
        (∀ r : R, r • z = 0 → r ∈ p) ∧
        ∀ q : Ideal R, q.IsPrime →
          (∀ r : R, r • z = 0 → r ∈ q) →
          q ≤ p → p ≤ q) →
      ∃ s : R, s ∉ p ∧ s • (x - y) = 0) →
    x = y := by
  intro R _ M _ _ x y h
  by_contra hxy
  let v : M := x - y
  have hv : v ≠ 0 := by simpa [v] using (sub_ne_zero.mpr hxy)
  let I : Ideal R := Submodule.colon (⊥ : Submodule R M) {v}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := by simp [htop]
    have hzero : (1 : R) • v ∈ (⊥ : Submodule R M) := by
      simpa [I, Submodule.mem_colon_singleton] using h1
    apply hv
    simpa using hzero
  obtain ⟨p, hp⟩ := I.nonempty_minimalPrimes hI
  have hpprime : p.IsPrime := hp.1.1
  have hpI : I ≤ p := hp.1.2
  have hminimal : ∀ q : Ideal R, q.IsPrime →
      (∀ r : R, r • v = 0 → r ∈ q) → q ≤ p → p ≤ q := by
    intro q hq hqann hqp
    apply hp.2
    · refine ⟨hq, ?_⟩
      intro r hr
      exact hqann r (by simpa [I, Submodule.mem_colon_singleton] using hr)
    · exact hqp
  have hvann : ∀ r : R, r • v = 0 → r ∈ p := by
    intro r hr
    exact hpI (by simpa [I, Submodule.mem_colon_singleton] using hr)
  obtain ⟨s, hsnot, hs⟩ := h p hpprime ⟨v, hvann, hminimal⟩
  exact hsnot (hpI (by simpa [I, Submodule.mem_colon_singleton] using hs))
