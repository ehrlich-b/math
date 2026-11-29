module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Restriction of Transitive Relation is Transitive\"", "url": "https://proofwiki.org/wiki/Restriction_of_Transitive_Relation_is_Transitive"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-sd9whwid.lean"], "exit": 0}, "proof_sha256": "5e390745e49cc960d673ad302cbec0d62306905486b67509a39085d0479349fe", "stored_at": "2026-11-24T16:01:04+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\RR \subseteq S \times S$ be a [[Definition:Transitive Relation|transitive relation]] on $S$.
Let $T \subseteq S$ be a [[Definition:Subset|subset]] of $S$.
Let $\RR {\restriction_T} \subseteq T \times T$ be the [[Definition:Restriction of Relation|restriction]] of $\RR$ to $T$.
Then $\RR {\restriction_T}$ is a [[Definition:Transitive Relation|transitive relation]] on $T$.

Citation: {"source": "ProofWiki, \"Restriction of Transitive Relation is Transitive\"", "url": "https://proofwiki.org/wiki/Restriction_of_Transitive_Relation_is_Transitive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4677_34b17e3569 : ∀ {α : Type*} (S T : Set α) (R : Set (α × α)),
  R ⊆ S ×ˢ S →
  T ⊆ S →
  (∀ x y z, x ∈ S → y ∈ S → z ∈ S →
    (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R) →
  ∀ x y z,
    (x, y) ∈ R ∩ (T ×ˢ T) →
    (y, z) ∈ R ∩ (T ×ˢ T) →
    (x, z) ∈ R ∩ (T ×ˢ T) := by
  intro α S T R hRS hTS htrans x y z hxy hyz
  simp only [Set.mem_inter_iff, Set.mem_prod] at hxy hyz ⊢
  exact ⟨htrans x y z (hTS hxy.2.1) (hTS hxy.2.2) (hTS hyz.2.2) hxy.1 hyz.1,
    ⟨hxy.2.1, hyz.2.2⟩⟩
