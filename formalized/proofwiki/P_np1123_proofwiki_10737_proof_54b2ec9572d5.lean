module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Union of Open Sets of Neighborhood Space is Open\"", "url": "https://proofwiki.org/wiki/Union_of_Open_Sets_of_Neighborhood_Space_is_Open"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-nm5vyb0p.lean"], "exit": 0}, "proof_sha256": "54b2ec9572d5749af67d399d1768d2c6253cc68490054b26ac4d90b90551a657", "stored_at": "2026-11-24T17:00:42+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Neighborhood Space|neighborhood space]].
Let $I$ be an [[Definition:Indexing Set|indexing set]].
Let $\family {U_\alpha}_{\alpha \mathop \in I}$ be a [[Definition:Indexed Family of Sets|family]] of [[Definition:Open Set (Neighborhood Space)|open sets]] of $\struct {S, \NN}$ indexed by $I$.
Then their [[Definition:Union of Family|union]] $\ds \bigcup_{\alpha \mathop \in I} U_i$ is an [[Definition:Open Set (Neighborhood Space)|open set]] of $\struct {S, \NN}$.

Citation: {"source": "ProofWiki, \"Union of Open Sets of Neighborhood Space is Open\"", "url": "https://proofwiki.org/wiki/Union_of_Open_Sets_of_Neighborhood_Space_is_Open", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10737_86f7a5b388 : ∀ {S I : Type*} [TopologicalSpace S] (U : I → Set S), (∀ i, IsOpen (U i)) → IsOpen (⋃ i, U i) := by
  intro S I _ U h
  exact isOpen_iUnion h
