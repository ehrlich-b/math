module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closure is Closed/Power Set\"", "url": "https://proofwiki.org/wiki/Closure_is_Closed/Power_Set"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-pdm_jw2l.lean"], "exit": 0}, "proof_sha256": "3182a354888b45590dbf6d25f63c0dcdaa8bc0cc7d42997c78c7cfacd544992b", "stored_at": "2026-11-24T16:00:57+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\powerset S$ be the [[Definition:Power Set|power set]] of $S$.
Let $\cl: \powerset S \to \powerset S$ be a [[Definition:Closure Operator|closure operator]].
Let $T \subseteq S$.
Then $\map \cl T$ is a [[Definition:Closed Set under Closure Operator|closed set]] with respect to $\cl$.

Citation: {"source": "ProofWiki, \"Closure is Closed/Power Set\"", "url": "https://proofwiki.org/wiki/Closure_is_Closed/Power_Set", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7293_42bb2165a0 : ∀ (S : Type*) (cl : Set S → Set S),
    (∀ T, T ⊆ cl T) →
    (∀ A B, A ⊆ B → cl A ⊆ cl B) →
    (∀ T, cl (cl T) ⊆ cl T) →
    ∀ T, cl (cl T) = cl T := by
  intro S cl hInfl hMono hIdem T
  exact Set.Subset.antisymm (hIdem T) (hMono T (cl T) (hInfl T))
