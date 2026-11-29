module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Epimorphism from Division Ring to Ring\"", "url": "https://proofwiki.org/wiki/Epimorphism_from_Division_Ring_to_Ring"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8t_2t_9c.lean"], "exit": 0}, "proof_sha256": "9c85a0152a8468e39ec265f0f048792c6a2092081637fedc5d51f5a5306bf3d4", "stored_at": "2026-11-24T15:01:07+00:00"}
-/

public section

/--
Let $\left({K, +, \circ}\right)$ be a [[Definition:Division Ring|division ring]] whose [[Definition:Ring Zero|zero]] is $0_K$.
Let $\left({R, +, \circ}\right)$ be a [[Definition:Ring (Abstract Algebra)|ring]] whose [[Definition:Ring Zero|zero]] is $0_R$.
Let $\phi: K \to R$ be a [[Definition:Ring Epimorphism|ring epimorphism]].
Then one of the following applies:
:$(1): \quad R$ is a [[Definition:Null Ring|null ring]]
:$(2): \quad R$ is a [[Definition:Division Ring|division ring]] and $\phi$ is a [[Definition:Ring Isomorphism|ring isomorphism]].

Citation: {"source": "ProofWiki, \"Epimorphism from Division Ring to Ring\"", "url": "https://proofwiki.org/wiki/Epimorphism_from_Division_Ring_to_Ring", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_493_4cdbb916b7 : ∀ (K R : Type*) [DivisionRing K] [Ring R] (φ : K →+* R), Function.Surjective φ → Subsingleton R ∨ (∃ e : K ≃+* R, e.toRingHom = φ) := by
  intro K R _ _ φ hsurj
  by_cases hR : Subsingleton R
  · exact Or.inl hR
  · right
    have h01 : (0 : R) ≠ 1 := by
      intro h
      exact hR (subsingleton_of_zero_eq_one h)
    have hinj : Function.Injective φ := by
      intro x y hxy
      by_contra hxy'
      have hzero : φ (x - y) = 0 := by
        rw [map_sub, hxy, sub_self]
      have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hxy'
      have hone : φ (x - y) * φ ((x - y)⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hdiff, map_one]
      rw [hzero] at hone
      exact h01 (by simpa using hone)
    exact ⟨RingEquiv.ofBijective φ ⟨hinj, hsurj⟩, rfl⟩
