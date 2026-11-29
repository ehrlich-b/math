module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Empty Set is Open in Neighborhood Space\"", "url": "https://proofwiki.org/wiki/Empty_Set_is_Open_in_Neighborhood_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-055918-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6110ukz0.lean"], "exit": 0}, "proof_sha256": "56033049a5d82c7daaf98ffe9f4cb18dc87c4054bf8a01a091860d0819274275", "stored_at": "2026-11-24T12:00:36+00:00"}
-/

public section

/--
Let $\struct {S, \mathcal N}$ be a [[Definition:Neighborhood Space|neighborhood space]].
Then the [[Definition:Empty Set|empty set]] $\varnothing$ is an [[Definition:Open Set (Neighborhood Space)|open set]] of $\struct {S, \mathcal N}$.

Citation: {"source": "ProofWiki, \"Empty Set is Open in Neighborhood Space\"", "url": "https://proofwiki.org/wiki/Empty_Set_is_Open_in_Neighborhood_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10734_d66034cc90 : ∀ (S : Type*) (𝓝 : S → Filter S),
    (∀ (x : S) (U : Set S), U ∈ 𝓝 x → x ∈ U) →
    (∀ (x : S) (U : Set S), U ∈ 𝓝 x →
      ∃ V ∈ 𝓝 x, ∀ y ∈ V, U ∈ 𝓝 y) →
    Set.MapsTo id (∅ : Set S) {x | (∅ : Set S) ∈ 𝓝 x} := by
  simp [Set.MapsTo]
