module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sorgenfrey Line is Hausdorff\"", "url": "https://proofwiki.org/wiki/Sorgenfrey_Line_is_Hausdorff"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9gnszfnk.lean"], "exit": 0}, "proof_sha256": "5d7bc3bc8087b4954605b83347717fd4fa443172840a2c92fa3f278d79569779", "stored_at": "2026-11-24T12:00:40+00:00"}
-/

public section

/--
Let $T = \struct {\R, \tau}$ be the [[Definition:Sorgenfrey Line|Sorgenfrey line]].
Then $T$ is [[Definition:Hausdorff Space|Hausdorff]].

Citation: {"source": "ProofWiki, \"Sorgenfrey Line is Hausdorff\"", "url": "https://proofwiki.org/wiki/Sorgenfrey_Line_is_Hausdorff", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4049_b6b03857ce : @T2Space ℝ (TopologicalSpace.generateFrom {s : Set ℝ | ∃ a b : ℝ, s = Set.Ico a b}) := by
  let := TopologicalSpace.generateFrom {s : Set ℝ | ∃ a b : ℝ, s = Set.Ico a b}
  refine ⟨?_⟩
  intro x y hxy
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨Set.Ico x y, Set.Ico y (y + 1), ?_, ?_, ?_, ?_, ?_⟩
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, y, rfl⟩
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨y, y + 1, rfl⟩
    · exact ⟨le_rfl, h⟩
    · exact ⟨le_rfl, lt_add_of_pos_right y (by norm_num)⟩
    · rw [Set.disjoint_left]
      intro z hz₁ hz₂
      exact (not_lt_of_ge hz₂.1) hz₁.2
  · refine ⟨Set.Ico x (x + 1), Set.Ico y x, ?_, ?_, ?_, ?_, ?_⟩
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, x + 1, rfl⟩
    · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨y, x, rfl⟩
    · exact ⟨le_rfl, lt_add_of_pos_right x (by norm_num)⟩
    · exact ⟨le_rfl, h⟩
    · rw [Set.disjoint_left]
      intro z hz₁ hz₂
      exact (not_lt_of_ge hz₁.1) hz₂.2
