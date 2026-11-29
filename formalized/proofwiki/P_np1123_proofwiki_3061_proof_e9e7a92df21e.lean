module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Subset of Indiscrete Space is Everywhere Dense\"", "url": "https://proofwiki.org/wiki/Subset_of_Indiscrete_Space_is_Everywhere_Dense"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mskv7uc5.lean"], "exit": 0}, "proof_sha256": "e9e7a92df21ec17e18f05d1c6c7e2120c8d147631fcda966c88fc1de7fccb98d", "stored_at": "2026-11-24T15:01:04+00:00"}
-/

public section

/--
Let $T = \struct {S, \set {\O, S} }$ be an [[Definition:Indiscrete Space|indiscrete topological space]].
Let $H \subseteq S$ such that $H \ne \O$.
Then $H$ is [[Definition:Everywhere Dense|everywhere dense]].

Citation: {"source": "ProofWiki, \"Subset of Indiscrete Space is Everywhere Dense\"", "url": "https://proofwiki.org/wiki/Subset_of_Indiscrete_Space_is_Everywhere_Dense", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3061_7dc913af2a : ∀ (S : Type*) [TopologicalSpace S] (H : Set S),
    (∀ U : Set S, IsOpen U ↔ U = ∅ ∨ U = Set.univ) → H ≠ ∅ → Dense H := by
  intro S inst H htop hH
  rw [dense_iff_inter_open]
  intro U hU hUn
  rcases (htop U).mp hU with rfl | rfl
  · simp at hUn
  · obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hH
    exact ⟨x, by simp, hx⟩
