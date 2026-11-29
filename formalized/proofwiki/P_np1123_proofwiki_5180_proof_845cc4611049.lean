module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Preimage of Intersection under Relation/Family of Sets\"", "url": "https://proofwiki.org/wiki/Preimage_of_Intersection_under_Relation/Family_of_Sets"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ssmhng2s.lean"], "exit": 0}, "proof_sha256": "845cc4611049d7132272054297ebc913907c30509bb924f211237375563b04de", "stored_at": "2026-11-24T14:00:26+00:00"}
-/

public section

/--
Let $S$ and $T$ be [[Definition:Set|sets]].
Let $\family {T_i}_{i \mathop \in I}$ be a [[Definition:Indexed Family of Sets|family of subsets]] of $T$.
Let $\RR \subseteq S \times T$ be a [[Definition:Relation|relation]].
Then:
:$\ds \RR^{-1} \sqbrk {\bigcap_{i \mathop \in I} T_i} \subseteq \bigcap_{i \mathop \in I} \RR^{-1} \sqbrk {T_i}$
where $\ds \bigcap_{i \mathop \in I} T_i$ denotes the [[Definition:Intersection of Family|intersection of $\family {T_i}_{i \mathop \in I}$]].

Citation: {"source": "ProofWiki, \"Preimage of Intersection under Relation/Family of Sets\"", "url": "https://proofwiki.org/wiki/Preimage_of_Intersection_under_Relation/Family_of_Sets", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5180_2c0ff40041 : ∀ {S T I : Type*} (T_i : I → Set T) (R : S → T → Prop),
    {s : S | ∃ t : T, (∀ i : I, t ∈ T_i i) ∧ R s t} ⊆
      {s : S | ∀ i : I, ∃ t : T, t ∈ T_i i ∧ R s t} := by
  intro S T I T_i R s ⟨t, ht, hR⟩ i
  exact ⟨t, ht i, hR⟩
