module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Continuity of Linear Transformations\"", "url": "https://proofwiki.org/wiki/Continuity_of_Linear_Transformations"}
Model: gpt-6-luna
Run ID: chunk-1124-055918-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ai67ng2z.lean"], "exit": 0}, "proof_sha256": "e4a5e55936d326563acaaf93ef79ccd168790aba5eda1f5a4bd27c3281919121", "stored_at": "2026-11-24T12:00:36+00:00"}
-/

public section

/--
Let $H, K$ be [[Definition:Hilbert Space|Hilbert spaces]], and let $A: H \to K$ be a [[Definition:Linear Transformation|linear transformation]].
Then the following four statements are equivalent:
:$(1): \quad A$ is [[Definition:Continuous Mapping (Topology)|continuous]]
:$(2): \quad A$ is [[Definition:Continuous at Point of Topological Space|continuous]] at $\mathbf 0_H$
:$(3): \quad A$ is [[Definition:Continuous at Point of Topological Space|continuous]] at some point
:$(4): \quad \exists c > 0: \forall h \in H: \norm {\map A h}_K \le c \norm h_H$

Citation: {"source": "ProofWiki, \"Continuity of Linear Transformations\"", "url": "https://proofwiki.org/wiki/Continuity_of_Linear_Transformations", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4216_1c1531f26c : ∀ (𝕜 : Type*) (H : Type*) (K : Type*) [RCLike 𝕜]
      [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
      (A : H →ₗ[𝕜] K),
      List.TFAE [Continuous A, ContinuousAt A (0 : H),
        (∃ h : H, ContinuousAt A h),
        (∃ c : ℝ, 0 < c ∧ ∀ h : H, ‖A h‖ ≤ c * ‖h‖)] := by
  intro 𝕜 H K _ _ _ _ _ _ _ A
  let P : Prop := Continuous A
  have h₂ : ContinuousAt A (0 : H) ↔ P :=
    ⟨continuous_of_continuousAt_zero A, fun h => h.continuousAt⟩
  have h₃ : (∃ h : H, ContinuousAt A h) ↔ P := by
    constructor
    · rintro ⟨x, hx⟩
      have ht₀ : ContinuousAt (fun y : H => y + x) 0 :=
        continuousAt_id.add continuousAt_const
      have hx' : ContinuousAt A (0 + x) := by simpa using hx
      have hcomp : ContinuousAt (fun y : H => A (y + x)) 0 :=
        ContinuousAt.comp (f := fun y : H => y + x) (x := 0) hx' ht₀
      have hsub : ContinuousAt (fun y : H => A (y + x) - A x) 0 :=
        hcomp.sub continuousAt_const
      exact continuous_of_continuousAt_zero A (by simpa [map_add] using hsub)
    · intro h
      exact ⟨0, h.continuousAt⟩
  have h₄ : (∃ c : ℝ, 0 < c ∧ ∀ h : H, ‖A h‖ ≤ c * ‖h‖) ↔ P := by
    constructor
    · rintro ⟨c, _, hc⟩
      exact AddMonoidHomClass.continuous_of_bound A c hc
    · intro h
      let B : H →L[𝕜] K := ⟨A, h⟩
      exact B.bound
  refine List.tfae_of_forall (b := P) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact h₂
  · exact h₃
  · exact h₄
