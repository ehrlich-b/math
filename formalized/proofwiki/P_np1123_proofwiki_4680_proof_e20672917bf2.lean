module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Restriction of Antireflexive Relation is Antireflexive\"", "url": "https://proofwiki.org/wiki/Restriction_of_Antireflexive_Relation_is_Antireflexive"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mhuil4e1.lean"], "exit": 0}, "proof_sha256": "e20672917bf27761117d38ec2d7d88edd9649c1ebe29cea92061a82ec4b1c8a7", "stored_at": "2026-11-24T15:01:20+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\mathcal R \subseteq S \times S$ be an [[Definition:Antireflexive Relation|antireflexive relation]] on $S$.
Let $T \subseteq S$ be a [[Definition:Subset|subset]] of $S$.
Let $\mathcal R \restriction_T \ \subseteq T \times T$ be the [[Definition:Restriction of Relation|restriction]] of $\mathcal R$ to $T$.
Then $\mathcal R \restriction_T$ is an [[Definition:Antireflexive Relation|antireflexive relation]] on $T$.

Citation: {"source": "ProofWiki, \"Restriction of Antireflexive Relation is Antireflexive\"", "url": "https://proofwiki.org/wiki/Restriction_of_Antireflexive_Relation_is_Antireflexive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4680_b65a73e5e7 : ∀ {S : Type} (R : Set (S × S)), (∀ x : S, (x, x) ∉ R) → ∀ (T : Set S) (x : T), (x.1, x.1) ∉ R := by intro S R h T x; exact h x.1
