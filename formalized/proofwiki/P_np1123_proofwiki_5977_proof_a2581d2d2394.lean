module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Composition of Mapping with Inclusion is Restriction\"", "url": "https://proofwiki.org/wiki/Composition_of_Mapping_with_Inclusion_is_Restriction"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-g57f6kxk.lean"], "exit": 0}, "proof_sha256": "a2581d2d2394dae756eed3beb64d495f28fd2c29318d1b350517a1f67310e952", "stored_at": "2026-11-24T16:01:06+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]].
Let $f: S \to T$ be a [[Definition:Mapping|mapping]].
Let $A \subseteq S$ be a [[Definition:Subset|subset]] of the [[Definition:Domain of Mapping|domain]] of $S$.
Let $i_A: A \to S$ be the [[Definition:Inclusion Mapping|inclusion mapping]] from $A$ to $S$.
Then:
:$f \circ i_A = f \restriction_A$
where $f \restriction_A$ denotes the [[Definition:Restriction of Mapping|restriction]] of $f$ to $A$.

Citation: {"source": "ProofWiki, \"Composition of Mapping with Inclusion is Restriction\"", "url": "https://proofwiki.org/wiki/Composition_of_Mapping_with_Inclusion_is_Restriction", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5977_e6cb8332ba : ∀ {S T : Type*} (f : S → T) (A : Set S), (f ∘ Subtype.val) = A.domRestrict f := by
  intros
  rfl
