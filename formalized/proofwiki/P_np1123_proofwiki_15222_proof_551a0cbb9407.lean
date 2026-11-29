module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"F-Sigma Sets in Indiscrete Topology\"", "url": "https://proofwiki.org/wiki/F-Sigma_Sets_in_Indiscrete_Topology"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4egvotu_.lean"], "exit": 0}, "proof_sha256": "551a0cbb94072d5f4ed495183b63eeace5f8c992770d26f05a1fc6e1b502fb72", "stored_at": "2026-11-24T16:01:13+00:00"}
-/

public section

/--
$H$ is an [[Definition:F-Sigma Set|$F_\sigma$ ($F$-sigma) set]] of $T$ {{iff}} either $H = S$ or $H = \O$.

Citation: {"source": "ProofWiki, \"F-Sigma Sets in Indiscrete Topology\"", "url": "https://proofwiki.org/wiki/F-Sigma_Sets_in_Indiscrete_Topology", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15222_97c8192d8a : ∀ (S : Type*) [TopologicalSpace S] (H : Set S),
  (∀ U : Set S, IsOpen U → U = ∅ ∨ U = Set.univ) →
  ((∃ F : ℕ → Set S, (∀ n, IsClosed (F n)) ∧ H = ⋃ n, F n) ↔
    H = Set.univ ∨ H = ∅) := by
  intro S _ H hopen
  constructor
  · rintro ⟨F, hclosed, hF⟩
    have hclass : ∀ n, F n = Set.univ ∨ F n = ∅ := by
      intro n
      rcases hopen (F n)ᶜ (hclosed n).isOpen_compl with h | h
      · left
        ext x
        constructor
        · intro _
          simp
        · intro _
          have hx : x ∉ (F n)ᶜ := by rw [h]; simp
          simpa only [Set.mem_compl_iff, not_not] using hx
      · right
        ext x
        constructor
        · intro hx
          have hnot : x ∉ F n := by
            have hx' : x ∈ (F n)ᶜ := by rw [h]; simp
            simpa only [Set.mem_compl_iff] using hx'
          exact hnot hx
        · intro hx
          simp at hx
    by_cases hex : ∃ n, F n = Set.univ
    · left
      rw [hF]
      ext x
      constructor
      · intro _
        simp
      · intro _
        rcases hex with ⟨n, hn⟩
        exact Set.mem_iUnion.mpr ⟨n, by rw [hn]; simp⟩
    · right
      rw [hF]
      ext x
      constructor
      · intro hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
        rcases hclass n with hn | hn
        · exact (hex ⟨n, hn⟩).elim
        · rw [hn] at hxn
          simp at hxn
      · intro hx
        simp at hx
  · intro hH
    rcases hH with hH | hH
    · refine ⟨fun _ : ℕ => Set.univ, ?_, ?_⟩
      · intro n
        exact isClosed_univ
      · rw [hH]
        ext x
        simp
    · refine ⟨fun _ : ℕ => ∅, ?_, ?_⟩
      · intro n
        exact isClosed_empty
      · rw [hH]
        ext x
        simp
