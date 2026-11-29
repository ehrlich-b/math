module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Completely Hausdorff Property is Hereditary\"", "url": "https://proofwiki.org/wiki/Completely_Hausdorff_Property_is_Hereditary"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-2psdhv96.lean"], "exit": 0}, "proof_sha256": "4f8001f3f9ee12d908767735d025244bfda06b27d5d011e968fa1ab6d0297f82", "stored_at": "2026-11-24T13:00:27+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Topological Space|topological space]] which is a [[Definition:Completely Hausdorff Space|$T_{2 \frac 1 2}$ (completely Hausdorff) space]].
Let $T_H = \struct {H, \tau_H}$, where $\O \subset H \subseteq S$, be a [[Definition:Topological Subspace|subspace]] of $T$.
Then $T_H$ is a [[Definition:Completely Hausdorff Space|$T_{2 \frac 1 2}$ (completely Hausdorff) space]].

Citation: {"source": "ProofWiki, \"Completely Hausdorff Property is Hereditary\"", "url": "https://proofwiki.org/wiki/Completely_Hausdorff_Property_is_Hereditary", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3457_d524ea4255 : ∀ (S : Type*) [TopologicalSpace S], (∀ x y : S, x ≠ y → ∃ f : S → ℝ, Continuous f ∧ f x ≠ f y) → ∀ (H : Set S), H.Nonempty → ∀ x y : H, x ≠ y → ∃ f : H → ℝ, Continuous f ∧ f x ≠ f y := by
  intro S _ h H hH x y hxy
  have hval : (x : S) ≠ (y : S) := by
    intro h'
    apply hxy
    exact Subtype.ext h'
  obtain ⟨f, hf, hsep⟩ := h x y hval
  exact ⟨fun z => f z.1, hf.comp continuous_subtypeVal, hsep⟩
