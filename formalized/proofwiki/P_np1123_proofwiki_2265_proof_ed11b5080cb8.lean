module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set Difference Union First Set is First Set\"", "url": "https://proofwiki.org/wiki/Set_Difference_Union_First_Set_is_First_Set"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-c1enn1fl.lean"], "exit": 0}, "proof_sha256": "ed11b5080cb8aab6e7ce0040f9f236909837c6f54170ec0ecd26772b7df23166", "stored_at": "2026-11-24T12:00:34+00:00"}
-/

public section

/--
:$\paren {S \setminus T} \cup S = S$

Citation: {"source": "ProofWiki, \"Set Difference Union First Set is First Set\"", "url": "https://proofwiki.org/wiki/Set_Difference_Union_First_Set_is_First_Set", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2265_0d8b52c6a8 : ∀ {α : Type*} (S T : Set α), Set.union (Set.diff S T) S = S := by
  intro α S T
  ext x
  constructor
  · rintro (⟨h, _⟩ | h) <;> exact h
  · exact Or.inr
