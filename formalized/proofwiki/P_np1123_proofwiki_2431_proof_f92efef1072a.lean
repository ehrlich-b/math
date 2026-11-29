module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power of Product in Abelian Group\"", "url": "https://proofwiki.org/wiki/Power_of_Product_in_Abelian_Group"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zcte7nkx.lean"], "exit": 0}, "proof_sha256": "f92efef1072a1d4184509c380f4c6d9e6def164ff8eda7b64140d33f5f69106d", "stored_at": "2026-11-24T12:00:40+00:00"}
-/

public section

/--
Let $\struct {G, \circ}$ be an [[Definition:Abelian Group|abelian group]].
Then:
:$\forall x, y \in G: \forall k \in \Z: \paren {x \circ y}^k = x^k \circ y^k$

Citation: {"source": "ProofWiki, \"Power of Product in Abelian Group\"", "url": "https://proofwiki.org/wiki/Power_of_Product_in_Abelian_Group", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2431_fdc43e0d2d : ∀ (G : Type*) [CommGroup G] (x y : G) (k : ℤ), (x * y) ^ k = x ^ k * y ^ k := by
  intros
  exact mul_zpow _ _ _
