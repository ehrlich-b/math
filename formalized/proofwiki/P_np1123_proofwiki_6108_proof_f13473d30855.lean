module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence and Uniqueness of Identification Topology\"", "url": "https://proofwiki.org/wiki/Existence_and_Uniqueness_of_Identification_Topology"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4g0_et_g.lean"], "exit": 0}, "proof_sha256": "f13473d3085590ebdb143df39a96ca6f513f54e3f7bfd1643bb710af7380fd5e", "stored_at": "2026-11-24T16:00:56+00:00"}
-/

public section

/--
Let $T_1 = \left({S_1, \tau_1}\right)$ be a [[Definition:Topological Space|topological space]].
Let $S_2$ be a [[Definition:Set|set]].
Let $f: S_1 \to S_2$ be a [[Definition:Mapping|mapping]].
Let $\tau_2$ be the [[Definition:Identification Topology|identification topology on $S_2$ with respect to $f$ and $\left({S_1, \tau_1}\right)$]].
Then the [[Definition:Identification Topology|identification topology]] on $S_2$ with respect to $f$ and $\left({S_1, \tau_1}\right)$ always exists and is [[Definition:Unique|unique]].

Citation: {"source": "ProofWiki, \"Existence and Uniqueness of Identification Topology\"", "url": "https://proofwiki.org/wiki/Existence_and_Uniqueness_of_Identification_Topology", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6108_246b3322dc : ∀ {S₁ S₂ : Type*} [τ₁ : TopologicalSpace S₁] (f : S₁ → S₂), ∃! τ₂ : TopologicalSpace S₂, ∀ U : Set S₂, @IsOpen S₂ τ₂ U ↔ @IsOpen S₁ τ₁ (f ⁻¹' U) := by
  intro S₁ S₂ τ₁ f
  refine ⟨TopologicalSpace.coinduced f τ₁, fun _ => Iff.rfl, ?_⟩
  intro τ₂ h
  ext U
  exact h U
