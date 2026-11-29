module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Characterization of Extended Real Sigma-Algebra\"", "url": "https://proofwiki.org/wiki/Characterization_of_Extended_Real_Sigma-Algebra"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5_5_8x7d.lean"], "exit": 0}, "proof_sha256": "ac93d908b6eb3c1354a8a0efdae52d70edd1981d463111e49f82ae43f64b1484", "stored_at": "2026-11-24T13:00:32+00:00"}
-/

public section

/--
Let $\mathcal B \left({\R}\right)$ be the [[Definition:Borel Sigma-Algebra|Borel $\sigma$-algebra]] on $\R$.
Let $\overline{\mathcal B}$ be the [[Definition:Extended Real Sigma-Algebra|extended real $\sigma$-algebra]].
Define $\mathcal S := \mathcal P \left({\left\{{+\infty, -\infty}\right\}}\right)$, where $\mathcal P$ denotes [[Definition:Power Set|power set]].
Then:
:$\overline{\mathcal B} = \left\{{B \cup S: B \in \mathcal B \left({\R}\right), S \in \mathcal S}\right\}$

Citation: {"source": "ProofWiki, \"Characterization of Extended Real Sigma-Algebra\"", "url": "https://proofwiki.org/wiki/Characterization_of_Extended_Real_Sigma-Algebra", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4711_efc4981434 : ({s : Set EReal | MeasurableSet s} = {s : Set EReal | ∃ B : Set ℝ, MeasurableSet B ∧ ∃ S : Set EReal, S ⊆ ({⊤, ⊥} : Set EReal) ∧ s = (Set.image (fun x : ℝ => (x : EReal)) B) ∪ S}) := by
  classical
  ext s
  constructor
  · intro hs
    let B : Set ℝ := (fun x : ℝ => (x : EReal)) ⁻¹' s
    have hB : MeasurableSet B := hs.preimage measurable_coe_real_ereal
    have hEq : s = (Set.image (fun x : ℝ => (x : EReal)) B) ∪
        (s ∩ ({⊤, ⊥} : Set EReal)) := by
      ext x
      constructor
      · intro hx
        by_cases he : x ∈ ({⊤, ⊥} : Set EReal)
        · exact Or.inr ⟨hx, he⟩
        · left
          have hxrange : x ∈ Set.range (fun y : ℝ => (y : EReal)) := by
            rw [EReal.range_coe]
            simpa [and_comm] using he
          rcases hxrange with ⟨y, hy⟩
          refine ⟨y, ?_, hy⟩
          change (y : EReal) ∈ s
          simpa [hy] using hx
      · rintro (⟨y, hy, rfl⟩ | ⟨hy, _⟩)
        · change (y : EReal) ∈ s
          simpa [B] using hy
        · exact hy
    refine ⟨B, hB, ?_⟩
    exact ⟨s ∩ ({⊤, ⊥} : Set EReal), Set.inter_subset_right, hEq⟩
  · rintro ⟨B, hB, S, hS, hEq⟩
    rw [hEq]
    have hSf : S.Finite :=
      ((Set.finite_singleton (⊥ : EReal)).insert ⊤).subset hS
    exact (EReal.measurableEmbedding_coe.measurableSet_image.mpr hB).union
      hSf.measurableSet
