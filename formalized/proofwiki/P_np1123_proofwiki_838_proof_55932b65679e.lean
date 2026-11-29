module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Pullback of Quotient Group Isomorphism is Subgroup\"", "url": "https://proofwiki.org/wiki/Pullback_of_Quotient_Group_Isomorphism_is_Subgroup"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-l65k6rf4.lean"], "exit": 0}, "proof_sha256": "55932b65679e3a100836a7677366199bc8af9ea667ad7fb2a66d6be158d40687", "stored_at": "2026-11-24T15:01:12+00:00"}
-/

public section

/--
Let $\struct {G, \circ}$ be a [[Definition:Group|group]] whose [[Definition:Identity Element|identity element]] is $e_G$.
Let $\struct {H, *}$ be a [[Definition:Group|group]] whose [[Definition:Identity Element|identity element]] is $e_H$.
Let $N \lhd G, K \lhd H$ be [[Definition:Normal Subgroup|normal subgroups]] of $G$ and $H$ respectively.
Let:
:$G / N \cong H / K$
where:
:$G / N$ denotes the [[Definition:Quotient Group|quotient]] of $G$ by $N$
:$\cong$ denotes [[Definition:Group Isomorphism|group isomorphism]].
Let $\theta: G / N \to H / K$ be such a [[Definition:Group Isomorphism|group isomorphism]].
Let $G \times^\theta H$ be the [[Definition:Pullback of Quotient Group Isomorphism|pullback of $G$ and $H$ via $\theta$]].
Then $G \times^\theta H$ is a [[Definition:Subgroup|subgroup]] of $G \times H$.

Citation: {"source": "ProofWiki, \"Pullback of Quotient Group Isomorphism is Subgroup\"", "url": "https://proofwiki.org/wiki/Pullback_of_Quotient_Group_Isomorphism_is_Subgroup", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_838_0c5e54752c : ∀ {G H : Type*} [Group G] [Group H]
    (N : Subgroup G) (K : Subgroup H) [N.Normal] [K.Normal]
    (θ : (G ⧸ N) ≃* (H ⧸ K)),
    ∃ S : Subgroup (G × H), ∀ p : G × H,
      p ∈ S ↔ θ (QuotientGroup.mk' N p.1) = QuotientGroup.mk' K p.2 := by
  intro G H _ _ N K _ _ θ
  refine ⟨{ carrier := {p | θ (QuotientGroup.mk' N p.1) = QuotientGroup.mk' K p.2}
           , one_mem' := by simp
           , mul_mem' := ?_
           , inv_mem' := ?_ }, ?_⟩
  · intro a b ha hb
    change θ (QuotientGroup.mk' N (a * b).1) = QuotientGroup.mk' K (a * b).2
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [ha, hb]
  · intro a ha
    change θ (QuotientGroup.mk' N a⁻¹.1) = QuotientGroup.mk' K a⁻¹.2
    simp only [Prod.fst_inv, Prod.snd_inv, map_inv]
    rw [ha]
  · exact fun p => Iff.rfl
