module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Stabilizer of Coset Action on Set of Subgroups\"", "url": "https://proofwiki.org/wiki/Stabilizer_of_Coset_Action_on_Set_of_Subgroups"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-p5brb31p.lean"], "exit": 0}, "proof_sha256": "d357b61b29475012e0a33665c561aaf59f56281aad42b8cd71f80c4aae5f7b07", "stored_at": "2026-11-24T14:00:38+00:00"}
-/

public section

/--
Let $\struct {G, \circ}$ be a [[Definition:Group|group]] whose [[Definition:Identity Element|identity]] is $e$.
Let $\powerset G$ denote the [[Definition:Power Set|power set]] of $G$.
Let $\HH \subseteq \powerset G$ denote the [[Definition:Set|set]] of [[Definition:Subgroup|subgroups]] of $G$.
Let $*$ be the [[Definition:Subset Product Action|subset product action]] on $\HH \subseteq \powerset G$ defined as:
:$\forall g \in G: \forall H \in \HH: g * H = g \circ H$
where $g \circ H$ is the [[Definition:Left Coset|(left) coset]] of $g$ by $H$.
Then the [[Definition:Stabilizer|stabilizer]] of $H$ in $\powerset G$ is $H$ itself:
:$\Stab H = H$

Citation: {"source": "ProofWiki, \"Stabilizer of Coset Action on Set of Subgroups\"", "url": "https://proofwiki.org/wiki/Stabilizer_of_Coset_Action_on_Set_of_Subgroups", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5557_7cd6dc697f : ∀ {G : Type*} [Group G] (H : Subgroup G),
    {g : G | (fun x : G => g * x) '' (H : Set G) = (H : Set G)} = (H : Set G) := by
  intro G _ H
  ext g
  constructor
  · intro h
    have hg : g ∈ (fun x : G => g * x) '' (H : Set G) := by
      exact ⟨1, H.one_mem, by simp⟩
    rw [h] at hg
    exact hg
  · intro hg
    apply Set.ext
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact H.mul_mem hg hx
    · intro hy
      refine ⟨g⁻¹ * y, H.mul_mem (H.inv_mem hg) hy, ?_⟩
      simp
