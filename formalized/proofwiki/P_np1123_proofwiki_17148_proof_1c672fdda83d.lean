module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Square Order 2 Matrices over Real Numbers form Ring with Unity\"", "url": "https://proofwiki.org/wiki/Square_Order_2_Matrices_over_Real_Numbers_form_Ring_with_Unity"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-pzunrqph.lean"], "exit": 0}, "proof_sha256": "1c672fdda83dbad67266be8033a0ae391e3bf6ea36f77ef658d0eaaa2b6631ad", "stored_at": "2026-11-24T15:01:01+00:00"}
-/

public section

/--
Let $S$ denote the [[Definition:Set|set]] of [[Definition:Square Matrix|square matrices]] of [[Definition:Order of Square Matrix|order $2$]] whose [[Definition:Matrix Entry|entries]] are the [[Definition:Real Number|set of real numbers]].
Then $S$ forms a [[Definition:Ring with Unity|ring with unity]] whose [[Definition:Unity|unity]] is the [[Definition:Square Matrix|matrix]] $\begin {pmatrix} 1 & 0 \\ 0 & 1 \end {pmatrix}$.

Citation: {"source": "ProofWiki, \"Square Order 2 Matrices over Real Numbers form Ring with Unity\"", "url": "https://proofwiki.org/wiki/Square_Order_2_Matrices_over_Real_Numbers_form_Ring_with_Unity", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17148_992f2f4658 : Nonempty (Ring (Matrix (Fin 2) (Fin 2) ℝ)) ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 1] := by
  constructor
  · exact ⟨inferInstance⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
