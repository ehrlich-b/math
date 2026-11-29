module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Metacompact Space is Countably Metacompact\"", "url": "https://proofwiki.org/wiki/Metacompact_Space_is_Countably_Metacompact"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-akpfrf_o.lean"], "exit": 0}, "proof_sha256": "a630e6dd3b73e6065f23906d215cd18dde58ea182ed1783e3989ed25a6ff6e26", "stored_at": "2026-11-24T14:00:37+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Metacompact Space|metacompact space]].
Then $T$ is a [[Definition:Countably Metacompact Space|countably metacompact space]].

Citation: {"source": "ProofWiki, \"Metacompact Space is Countably Metacompact\"", "url": "https://proofwiki.org/wiki/Metacompact_Space_is_Countably_Metacompact", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2843_b38969cb0c : ∀ (S : Type*) [TopologicalSpace S], (∀ (𝒰 : Set (Set S)), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ → ∃ 𝒱 : Set (Set S), (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = Set.univ ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ ∀ x : S, {V | V ∈ 𝒱 ∧ x ∈ V}.Finite) → ∀ (𝒰 : Set (Set S)), 𝒰.Countable → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ → ∃ 𝒱 : Set (Set S), (∀ V ∈ 𝒱, IsOpen V) ∧ ⋃₀ 𝒱 = Set.univ ∧ (∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U) ∧ ∀ x : S, {V | V ∈ 𝒱 ∧ x ∈ V}.Finite := by
  intros S inst hMet 𝒰 hCount hOpen hCover
  exact hMet 𝒰 hOpen hCover
