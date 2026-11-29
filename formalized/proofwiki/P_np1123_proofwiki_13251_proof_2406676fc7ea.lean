module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Universal Property of Direct Product of Modules\"", "url": "https://proofwiki.org/wiki/Universal_Property_of_Direct_Product_of_Modules"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-0ji_b6_u.lean"], "exit": 0}, "proof_sha256": "2406676fc7ea56c1c03faa548f3935d7ef52c1658ca4cefb60b40f5412e23aee", "stored_at": "2026-11-24T15:01:17+00:00"}
-/

public section

/--
Let $R$ be a [[Definition:Ring (Abstract Algebra)|ring]].
Let $N$ be an $R$-module.
Let $\left({M_i}\right)_{i \mathop \in I}$ be a family of $R$-modules.
Let $M = \displaystyle \prod_{i \mathop \in I} M_i$ be their [[Definition:Module Direct Product|direct product]].
Let $\left({\psi_i}\right)_{i \mathop \in I}$ be a family of $R$-module morphisms $N \to M_i$.
Then there exists a unique morphism:
:$\Psi: N \to M$
such that:
: $\forall i: \psi_i = \pi_i \circ \Psi$
where $\pi_i: M \to M_i$ is the $i$th canonical projection.

Citation: {"source": "ProofWiki, \"Universal Property of Direct Product of Modules\"", "url": "https://proofwiki.org/wiki/Universal_Property_of_Direct_Product_of_Modules", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13251_7f48e98867 : ∀ (R : Type*) [Ring R] (I : Type*) (N : Type*) [AddCommMonoid N] [Module R N]
    (M : I → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (ψ : ∀ i, N →ₗ[R] M i),
    ∃! Ψ : N →ₗ[R] (∀ i, M i), ∀ i, ψ i = (LinearMap.proj i).comp Ψ := by
  intro R _ I N _ _ M _ _ ψ
  refine ⟨LinearMap.pi ψ, ?_, ?_⟩
  · intro i
    simp
  · intro Ψ hΨ
    ext n i
    simpa [LinearMap.comp_apply] using
      (congrArg (fun f : N →ₗ[R] M i => f n) (hΨ i)).symm
