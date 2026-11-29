module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Smullyan's Drinking Principle\"", "url": "https://proofwiki.org/wiki/Smullyan's_Drinking_Principle"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-l83x1s4i.lean"], "exit": 0}, "proof_sha256": "6a218d143bdc7139ca941fbf261e40b8b72c4dc28efa4d7bf26961b2de79a240", "stored_at": "2026-11-24T13:00:29+00:00"}
-/

public section

/--
Suppose that at least one person is in the pub.
Then there is a person $x$ in the pub with the property that if $x$ is drinking, then everyone in the pub is drinking.

Citation: {"source": "ProofWiki, \"Smullyan's Drinking Principle\"", "url": "https://proofwiki.org/wiki/Smullyan's_Drinking_Principle", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6824_3e4d6aab0e : ∀ (Person : Type) (inPub drinking : Person → Prop), (∃ x, inPub x) → ∃ x, inPub x ∧ (drinking x → ∀ y, inPub y → drinking y) := by
  classical
  rintro Person inPub drinking ⟨x, hx⟩
  by_cases hn : ∃ x, inPub x ∧ ¬ drinking x
  · obtain ⟨x, hx, hnd⟩ := hn
    exact ⟨x, hx, fun hd y hy => False.elim (hnd hd)⟩
  · refine ⟨x, hx, ?_⟩
    intro hdx y hy
    by_contra hdy
    exact hn ⟨y, hy, hdy⟩
