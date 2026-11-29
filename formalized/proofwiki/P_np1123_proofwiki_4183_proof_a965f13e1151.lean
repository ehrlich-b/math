module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Surjection that Preserves Inner Product is Linear\"", "url": "https://proofwiki.org/wiki/Surjection_that_Preserves_Inner_Product_is_Linear"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-tjlnu6nc.lean"], "exit": 0}, "proof_sha256": "a965f13e115165162767739cc35f2b0a41263fac46f29e91378c236715727df9", "stored_at": "2026-11-24T12:00:41+00:00"}
-/

public section

/--
Let $H, K$ be [[Definition:Hilbert Space|Hilbert spaces]], and denote by $\left\langle{\cdot, \cdot}\right\rangle_H$ and $\left\langle{\cdot, \cdot}\right\rangle_K$ their respective [[Definition:Inner Product|inner products]].
Let $U: H \to K$ be a [[Definition:Surjection|surjection]] such that:
:$\forall g,h \in H: \left\langle{g, h}\right\rangle_H = \left\langle{Ug, Uh}\right\rangle_K$
Then $U$ is a [[Definition:Linear Mapping|linear map]], and hence an [[Definition:Isomorphism (Hilbert Spaces)|isomorphism]].

Citation: {"source": "ProofWiki, \"Surjection that Preserves Inner Product is Linear\"", "url": "https://proofwiki.org/wiki/Surjection_that_Preserves_Inner_Product_is_Linear", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4183_ab73fd3f54 : ∀ {𝕜 : Type*} [RCLike 𝕜] {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K] (U : H → K), Function.Surjective U → (∀ g h : H, inner 𝕜 g h = inner 𝕜 (U g) (U h)) → ∃ e : H ≃ₗᵢ[𝕜] K, ∀ x, e x = U x := by
  intro 𝕜 _ H K _ _ _ _ _ _ U hU h
  have hAdd : ∀ x y : H, U (x + y) = U x + U y := by
    intro x y
    apply hU.denseRange.eq_of_inner_left 𝕜
    intro z
    calc
      inner 𝕜 (U (x + y)) (U z) = inner 𝕜 (x + y) z := (h (x + y) z).symm
      _ = inner 𝕜 x z + inner 𝕜 y z := inner_add_left x y z
      _ = inner 𝕜 (U x) (U z) + inner 𝕜 (U y) (U z) := by rw [← h x z, ← h y z]
      _ = inner 𝕜 (U x + U y) (U z) := (inner_add_left (U x) (U y) (U z)).symm
  have hSmul : ∀ a : 𝕜, ∀ x : H, U (a • x) = a • U x := by
    intro a x
    apply hU.denseRange.eq_of_inner_left 𝕜
    intro z
    calc
      inner 𝕜 (U (a • x)) (U z) = inner 𝕜 (a • x) z := (h (a • x) z).symm
      _ = star a * inner 𝕜 x z := inner_smul_left x z a
      _ = star a * inner 𝕜 (U x) (U z) := by rw [h x z]
      _ = inner 𝕜 (a • U x) (U z) := (inner_smul_left (U x) (U z) a).symm
  have hNorm (x : H) : ‖U x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [@norm_sq_eq_re_inner 𝕜] using congrArg RCLike.re (h x x).symm
  let f : H →ₗ[𝕜] K :=
    { toFun := U
      map_add' := hAdd
      map_smul' := hSmul }
  let fi : H →ₗᵢ[𝕜] K := ⟨f, hNorm⟩
  refine ⟨LinearIsometryEquiv.ofSurjective fi hU, ?_⟩
  intro x
  change f x = U x
  rfl
