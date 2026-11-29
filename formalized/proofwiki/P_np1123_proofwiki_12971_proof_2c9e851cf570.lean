module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Meet is Intersection in Set of Ideals\"", "url": "https://proofwiki.org/wiki/Meet_is_Intersection_in_Set_of_Ideals"}
Model: gpt-6-luna
Run ID: chunk-1124-082513-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-l258rwrc.lean"], "exit": 0}, "proof_sha256": "2c9e851cf570f9db26043218c57d99ff1daee92faa1879c0f7e0bb2a2785c45f", "stored_at": "2026-11-24T14:00:35+00:00"}
-/

public section

/--
Let $\mathscr S = \struct {S, \wedge, \preceq}$ be a [[Definition:Meet Semilattice|meet semilattice]].
Let $\map {\mathit {Ids} } {\mathscr S}$ be the [[Definition:Set of Sets|set]] of all [[Definition:Ideal in Ordered Set|ideals]] in $\mathscr S$.
Let $P = \struct {\map {\mathit {Ids} } {\mathscr S}, \precsim}$ be an [[Definition:Ordered Set|ordered set]] where $\mathord \precsim = \mathord \subseteq \restriction_{\map {\mathit {Ids} } {\mathscr S} \times \map {\mathit {Ids} } {\mathscr S} }$
Let $I_1, I_2$ be [[Definition:Ideal in Ordered Set|ideals]] in $\mathscr S$.
Then
:$I_1 \wedge_P I_2 = I_1 \cap I_2$

Citation: {"source": "ProofWiki, \"Meet is Intersection in Set of Ideals\"", "url": "https://proofwiki.org/wiki/Meet_is_Intersection_in_Set_of_Ideals", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12971_7565e972b3 : ∀ {α : Type*} [SemilatticeInf α] (I₁ I₂ : Order.Ideal α),
    ∃ K : Order.Ideal α,
      (K : Set α) = (I₁ : Set α) ∩ (I₂ : Set α) ∧
        ∀ J : Order.Ideal α,
          ((J : Set α) ⊆ (I₁ : Set α) ∧ (J : Set α) ⊆ (I₂ : Set α)) ↔
            (J : Set α) ⊆ (K : Set α) := by
  intro α _ I₁ I₂
  have hK : Order.IsIdeal ((I₁ : Set α) ∩ (I₂ : Set α)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab hb
      exact ⟨I₁.lower hab hb.1, I₂.lower hab hb.2⟩
    · obtain ⟨a, ha⟩ := I₁.nonempty
      obtain ⟨b, hb⟩ := I₂.nonempty
      exact ⟨a ⊓ b, I₁.lower inf_le_left ha, I₂.lower inf_le_right hb⟩
    · intro a ha b hb
      obtain ⟨c, hc, hac, hbc⟩ := I₁.directed a ha.1 b hb.1
      obtain ⟨d, hd, had, hbd⟩ := I₂.directed a ha.2 b hb.2
      refine ⟨c ⊓ d, ⟨I₁.lower inf_le_left hc, I₂.lower inf_le_right hd⟩, ?_, ?_⟩
      · exact le_inf hac had
      · exact le_inf hbc hbd
  refine ⟨hK.toIdeal, rfl, ?_⟩
  intro J
  simp only [Order.Ideal.coe_toIdeal, Set.subset_inter_iff]
