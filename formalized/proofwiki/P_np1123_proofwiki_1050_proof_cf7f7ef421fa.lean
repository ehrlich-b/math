module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Subgroup of Infinite Cyclic Group is Infinite Cyclic Group\"", "url": "https://proofwiki.org/wiki/Subgroup_of_Infinite_Cyclic_Group_is_Infinite_Cyclic_Group"}
Model: gpt-6-luna
Run ID: chunk-1124-102832-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-2timr307.lean"], "exit": 0}, "proof_sha256": "cf7f7ef421fadf4069ef4a1da0fc596838669d45789446ae97b53c624265ac10", "stored_at": "2026-11-24T17:00:42+00:00"}
-/

public section

/--
Let $G = \gen a$ be an [[Definition:Infinite Cyclic Group|infinite cyclic group]] [[Definition:Generator of Cyclic Group|generated]] by $a$, whose [[Definition:Identity Element|identity]] is $e$.
Let $g \in G, g \ne e: \exists k \in \Z, k \ne 0: g = a^k$.
Let $H = \gen g$.
Then $H \le G$ and $H \cong G$.
Thus, all [[Definition:Non-Trivial Subgroup|non-trivial]] [[Definition:Subgroup|subgroups]] of an [[Definition:Infinite Cyclic Group|infinite cyclic group]] are themselves [[Definition:Infinite Cyclic Group|infinite cyclic groups]].
A [[Definition:Subgroup|subgroup]] of $G = \gen a$ is denoted as follows:
:$n G := \gen {a^n}$
This notation is usually used in the [[Subgroups of Additive Group of Integers|context of $\struct {\Z, +}$]], where $n \Z$ is (informally) understood as '''the set of integer multiples of $n$'''.

Citation: {"source": "ProofWiki, \"Subgroup of Infinite Cyclic Group is Infinite Cyclic Group\"", "url": "https://proofwiki.org/wiki/Subgroup_of_Infinite_Cyclic_Group_is_Infinite_Cyclic_Group", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1050_3fde9339f1 : ∀ (G : Type*) [Group G] [IsCyclic G] [Infinite G] (g : G), g ≠ 1 → Subgroup.zpowers g ≤ ⊤ ∧ Nonempty (Subgroup.zpowers g ≃* G) := by
  intro G _ _ _ g hg
  refine ⟨le_top, ?_⟩
  have hbot : Subgroup.zpowers g ≠ ⊥ := by
    intro h
    have hmem : g ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_zpowers g
    exact hg (by simpa using hmem)
  have hEquiv : Subgroup.zpowers g ≃* G := by
    letI : IsCyclic (Subgroup.zpowers g) := Subgroup.isCyclic_zpowers g
    letI : Infinite (Subgroup.zpowers g) := IsCyclic.infinite_of_ne_bot (G := G) hbot
    exact (intCyclicMulEquiv (G := Subgroup.zpowers g)).symm.trans
      (intCyclicMulEquiv (G := G))
  exact ⟨hEquiv⟩
