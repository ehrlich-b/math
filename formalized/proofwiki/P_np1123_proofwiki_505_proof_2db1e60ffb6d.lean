module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Intersection with Normal Subgroup is Normal\"", "url": "https://proofwiki.org/wiki/Intersection_with_Normal_Subgroup_is_Normal"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-33kzch2a.lean"], "exit": 0}, "proof_sha256": "2db1e60ffb6d111b826598838048b88ba9d9e6b87f76977f57965d51804efb2e", "stored_at": "2026-11-24T15:01:08+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Group|group]].
Let $H$ be a [[Definition:Subgroup|subgroup]] of $G$, and let $N$ be a [[Definition:Normal Subgroup|normal subgroup]] of $G$.
Then $H \cap N$ is a [[Definition:Normal Subgroup|normal subgroup]] of $H$.

Citation: {"source": "ProofWiki, \"Intersection with Normal Subgroup is Normal\"", "url": "https://proofwiki.org/wiki/Intersection_with_Normal_Subgroup_is_Normal", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_505_b517ac73fc : ∀ {G : Type*} [Group G] (H N : Subgroup G) [N.Normal], ((H ⊓ N).comap H.subtype).Normal := by
  intro G _ H N hN
  refine ⟨fun n hn g => ?_⟩
  change H.subtype n ∈ H ⊓ N at hn
  have hnN : (n : G) ∈ N := hn.2
  change ((g * n * g⁻¹ : H) : G) ∈ H ⊓ N
  exact ⟨(g * n * g⁻¹).property, hN.conj_mem (n : G) hnN (g : G)⟩
