module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set Difference is not Associative\"", "url": "https://proofwiki.org/wiki/Set_Difference_is_not_Associative"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o4q23_uj.lean"], "exit": 0}, "proof_sha256": "5def0681de9ec24b33b77db59174422b5643c8cd48f62c1e3a7f811df4e1530e", "stored_at": "2026-11-24T16:00:54+00:00"}
-/

public section

/--
Let $R, S, T$ be [[Definition:Set|sets]].
The expression:
:$\paren {R \setminus S} \setminus T = R \setminus \paren {S \setminus T}$
holds exactly when $R \cap T = \O$.
Here $R \setminus S$ denotes [[Definition:Set Difference|set difference]].
Thus, [[Definition:Set Difference|set difference]] is not [[Definition:Associative Operation|associative]].

Citation: {"source": "ProofWiki, \"Set Difference is not Associative\"", "url": "https://proofwiki.org/wiki/Set_Difference_is_not_Associative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2176_36d2c3c9e7 : ∀ {α : Type*} (R S T : Set α), (R \ S) \ T = R \ (S \ T) ↔ R ∩ T = ∅ := by
  intro α R S T
  constructor
  · intro heq
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨hr, ht⟩
      have hrhs : x ∈ R \ (S \ T) := ⟨hr, fun hst => hst.2 ht⟩
      exact (heq.symm ▸ hrhs).2 ht
    · intro hfalse
      exact hfalse.elim
  · intro hdisj
    ext x
    simp only [Set.mem_sdiff]
    constructor
    · rintro ⟨⟨hr, hs⟩, ht⟩
      exact ⟨hr, fun hst => hs hst.1⟩
    · rintro ⟨hr, hst⟩
      have ht : x ∉ T := by
        intro hxt
        have hx : x ∈ R ∩ T := ⟨hr, hxt⟩
        simp [hdisj] at hx
      exact ⟨⟨hr, fun hs => hst ⟨hs, ht⟩⟩, ht⟩
