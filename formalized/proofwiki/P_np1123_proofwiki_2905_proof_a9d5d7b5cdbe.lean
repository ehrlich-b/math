module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Topological Space with One Quasicomponent is Connected\"", "url": "https://proofwiki.org/wiki/Topological_Space_with_One_Quasicomponent_is_Connected"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-oa8vf43o.lean"], "exit": 0}, "proof_sha256": "a9d5d7b5cdbe5decd236b0a738aff1b83ffd436e02b5776e0cfecc31531f5447", "stored_at": "2026-11-24T16:01:04+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Topological Space|topological space]] which has one [[Definition:Quasicomponent|quasicomponent]].
Then $T$ is [[Definition:Connected Topological Space|connected]].

Citation: {"source": "ProofWiki, \"Topological Space with One Quasicomponent is Connected\"", "url": "https://proofwiki.org/wiki/Topological_Space_with_One_Quasicomponent_is_Connected", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2905_a7b29d97a8 : ∀ (X : Type*) [TopologicalSpace X], Nonempty X →
    (∀ x y : X, ∀ s : Set X, IsClopen s → (x ∈ s ↔ y ∈ s)) → ConnectedSpace X := by
  intro X _ hne h
  rw [connectedSpace_iff_clopen]
  refine ⟨hne, ?_⟩
  intro s hs
  rcases hne with ⟨x⟩
  by_cases hx : x ∈ s
  · right
    ext y
    constructor
    · intro _
      trivial
    · intro _
      exact (h x y s hs).mp hx
  · left
    ext y
    constructor
    · intro hy
      exact False.elim (hx ((h x y s hs).mpr hy))
    · intro hy
      simp at hy
