module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Inverse of Identity Element is Itself\"", "url": "https://proofwiki.org/wiki/Inverse_of_Identity_Element_is_Itself"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-hfw9_3ln.lean"], "exit": 0}, "proof_sha256": "d8a29c2fe11d962471653235700efb427ae8f6914325dfd13be55c38eb1dce9e", "stored_at": "2026-11-24T14:00:33+00:00"}
-/

public section

/--
Let $\struct {S, \circ}$ be an [[Definition:Algebraic Structure|algebraic structure]] with an [[Definition:Identity Element|identity element]] $e$.
Let the [[Definition:Inverse Element|inverse]] of $e$ be $e^{-1}$.
Then:
: $e^{-1} = e$
That is, $e$ is [[Definition:Self-Inverse Element|self-inverse]].

Citation: {"source": "ProofWiki, \"Inverse of Identity Element is Itself\"", "url": "https://proofwiki.org/wiki/Inverse_of_Identity_Element_is_Itself", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_346_2083490082 : ∀ {S : Type*} (op : S → S → S) (e einv : S), (∀ x, op e x = x) → (∀ x, op x e = x) → op e einv = e → op einv e = e → einv = e := by
  intro S op e einv hleft hright hinvleft hinvright
  exact (hleft einv).symm.trans hinvleft
