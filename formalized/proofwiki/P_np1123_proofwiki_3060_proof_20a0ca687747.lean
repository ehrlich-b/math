module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Boundary of Boundary of Subset of Indiscrete Space\"", "url": "https://proofwiki.org/wiki/Boundary_of_Boundary_of_Subset_of_Indiscrete_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8_1q67xo.lean"], "exit": 0}, "proof_sha256": "20a0ca687747646ed9cc6d2df130f0bc2e2bc40aef436039146352e9324fbe55", "stored_at": "2026-11-24T15:01:04+00:00"}
-/

public section

/--
Let $T = \struct {S, \set {\O, S} }$ be an [[Definition:Indiscrete Space|indiscrete topological space]].
Let $H \subseteq S$.
Then:
:$\map \partial {\partial H} = \O$
where $\partial H$ denotes the [[Definition:Boundary (Topology)|boundary]] of $H$.

Citation: {"source": "ProofWiki, \"Boundary of Boundary of Subset of Indiscrete Space\"", "url": "https://proofwiki.org/wiki/Boundary_of_Boundary_of_Subset_of_Indiscrete_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3060_aa0504c625 : ∀ {α : Type*} [TopologicalSpace α], (∀ U : Set α, IsOpen U ↔ U = ∅ ∨ U = Set.univ) → ∀ H : Set α, frontier (frontier H) = ∅ := by
  intro α _ h H
  have hc : IsClosed (frontier H) := isClosed_frontier
  have ho : IsOpen (frontier H)ᶜ := hc.isOpen_compl
  rcases (h (frontier H)ᶜ).mp ho with he | hu
  · have hf : frontier H = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      by_contra hx
      have hx' : x ∈ (frontier H)ᶜ := by simpa only [Set.mem_compl_iff] using hx
      rw [he] at hx'
      simp at hx'
    simp [hf]
  · have hf : frontier H = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx' : x ∉ (frontier H)ᶜ := by simpa using hx
      rw [hu] at hx'
      exact hx' (Set.mem_univ x)
    simp [hf]
