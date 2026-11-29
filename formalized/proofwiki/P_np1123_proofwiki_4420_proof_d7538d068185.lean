module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Magma is Submagma of Itself\"", "url": "https://proofwiki.org/wiki/Magma_is_Submagma_of_Itself"}
Model: gpt-6-luna
Run ID: chunk-1124-101749-forge
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-a66re70r.lean"], "exit": 0}, "proof_sha256": "d7538d06818503ef3ef6c7d65d9204c53a78e547803e23b1ba4439eb05e14bbd", "stored_at": "2026-11-24T16:01:12+00:00"}
-/

public section

/--
Let $\left({S, \circ}\right)$ be a [[Definition:Magma|magma]].
Then $\left({S, \circ}\right)$ is a [[Definition:Submagma|submagma]] of itself.

Citation: {"source": "ProofWiki, \"Magma is Submagma of Itself\"", "url": "https://proofwiki.org/wiki/Magma_is_Submagma_of_Itself", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4420_5fe0f157b7 : ∀ (S : Type*) (op : S → S → S), Function.Bijective (Subtype.val : {x : S // x ∈ (Set.univ : Set S)} → S) ∧ ∀ x y : {x : S // x ∈ (Set.univ : Set S)}, (⟨op x.val y.val, by simp⟩ : {x : S // x ∈ (Set.univ : Set S)}).val = op x.val y.val := by
  intro S op
  refine ⟨⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro a b h
    exact Subtype.ext h
  · intro s
    exact ⟨⟨s, by simp⟩, rfl⟩
