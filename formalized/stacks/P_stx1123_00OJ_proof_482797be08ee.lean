module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 00OJ", "url": "https://stacks.math.columbia.edu/tag/00OJ"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-i6hc4h9c.lean"], "exit": 0}, "proof_sha256": "482797be08ee39c2e09f7ce01eddd4f46c5da3c5903aafa8fabfdcce68ae7ec5", "stored_at": "2026-11-24T12:00:41+00:00"}
-/

public section

/--
Suppose that $R \to S$ is a ring map such that $S$ is integral over $R$.
Then $\dim (R) \geq \dim(S)$, and every closed point of $\Spec(S)$
maps to a closed point of $\Spec(R)$.

Citation: {"source": "Stacks Project, Tag 00OJ", "url": "https://stacks.math.columbia.edu/tag/00OJ", "license": "GFDL-1.2"}
-/
theorem stx1123_00OJ_bafcd1353c : ∀ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.IsIntegral R S],
  ringKrullDim S ≤ ringKrullDim R ∧
  ∀ x : PrimeSpectrum S, IsClosed ({x} : Set (PrimeSpectrum S)) →
    IsClosed ({PrimeSpectrum.comap (algebraMap R S) x} : Set (PrimeSpectrum R)) := by
  intro R S _ _ _ _
  refine ⟨?_, ?_⟩
  · change Order.krullDim (PrimeSpectrum S) ≤ Order.krullDim (PrimeSpectrum R)
    apply Order.krullDim_le_of_strictMono
      (fun I => ⟨I.asIdeal.under R, inferInstance⟩)
    intro I J hIJ
    exact Ideal.IsIntegral.under_lt_under (R := R) hIJ
  · intro x hx
    exact PrimeSpectrum.isClosed_comap_singleton_of_isIntegral (algebraMap R S)
      (algebraMap_isIntegral_iff.mpr ‹Algebra.IsIntegral R S›) x hx
