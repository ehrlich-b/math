module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Null Sequences form Maximal Left and Right Ideal/Lemma 1/Lemma 1.3\"", "url": "https://proofwiki.org/wiki/Null_Sequences_form_Maximal_Left_and_Right_Ideal/Lemma_1/Lemma_1.3"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-u3w7gwkq.lean"], "exit": 0}, "proof_sha256": "e1251c1848493a476f0220488a34c536a63d151f676e796125a0236e11b225a4", "stored_at": "2026-11-24T13:00:38+00:00"}
-/

public section

/--
:$\quad \forall \sequence {x_n} \in \NN, \sequence {y_n} \in \CC: \sequence {x_n} \sequence {y_n} \in \NN, \sequence {y_n} \sequence {x_n} \in \NN$

Citation: {"source": "ProofWiki, \"Null Sequences form Maximal Left and Right Ideal/Lemma 1/Lemma 1.3\"", "url": "https://proofwiki.org/wiki/Null_Sequences_form_Maximal_Left_and_Right_Ideal/Lemma_1/Lemma_1.3", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16763_127e9c847b : ∀ (x y : ℕ → ℂ), Filter.Tendsto x Filter.atTop (nhds 0) → (∃ z : ℂ, Filter.Tendsto y Filter.atTop (nhds z)) → Filter.Tendsto (fun n => x n * y n) Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun n => y n * x n) Filter.atTop (nhds 0) := by
  rintro x y hx ⟨z, hz⟩
  exact ⟨by simpa using hx.mul hz, by simpa using hz.mul hx⟩
