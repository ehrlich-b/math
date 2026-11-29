module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Inverse Image Mapping Induced by Projection\"", "url": "https://proofwiki.org/wiki/Inverse_Image_Mapping_Induced_by_Projection"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-uto1mws6.lean"], "exit": 0}, "proof_sha256": "6a7ae814910fc97f6479d52ff354c5b43f1c9eaed4bf250d3e3096f767fe67c3", "stored_at": "2026-11-24T16:00:53+00:00"}
-/

public section

/--
Let $\family {S_i}_{i \mathop \in I}$ be a [[Definition:Indexed Family of Sets|family of sets]].
Let $\displaystyle S = \prod_{i \mathop \in I} S_i$ be the [[Definition:Cartesian Product of Family|Cartesian product]] of $\family {S_i}_{i \mathop \in I}$.
For each $j \in I$, let $\pr_j: S \to S_j$ denote the [[Definition:Projection on Family of Sets|$j$-th projection]].
For each $j \in I$ let $\pr_j^\gets: \powerset {S_i} \to \powerset S$ denote the [[Definition:Inverse Image Mapping of Mapping|inverse image mapping]] induced by $\pr_j$
Then for all $j \in I$, $\pr_j^\gets$ is the [[Definition:Mapping|mapping]] defined by:
:$\forall T \subseteq S_i: \map {\pr_j^\gets} T = \displaystyle \prod_{i \mathop \in I} T_i$
where:
:$T_i = \begin {cases} T & i = j \\ S_i & i \ne j \end {cases}$

Citation: {"source": "ProofWiki, \"Inverse Image Mapping Induced by Projection\"", "url": "https://proofwiki.org/wiki/Inverse_Image_Mapping_Induced_by_Projection", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18743_ad9afee592 : (∀ {α : Type*} {I : Type*} [DecidableEq I] (S : I → Set α) (j : I) (T : Set α), T ⊆ S j → {x : {f : I → α // ∀ i, f i ∈ S i} | x.val j ∈ T} = {x : {f : I → α // ∀ i, f i ∈ S i} | ∀ i, x.val i ∈ (if i = j then T else S i)}) := by
  intro α I _ S j T h
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx i
    by_cases hij : i = j
    · subst i
      simpa using hx
    · simpa [hij] using x.property i
  · intro hx
    simpa using hx j
