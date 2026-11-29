module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Quotient Group is Abelian iff All Commutators in Divisor\"", "url": "https://proofwiki.org/wiki/Quotient_Group_is_Abelian_iff_All_Commutators_in_Divisor"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-d7s19znp.lean"], "exit": 0}, "proof_sha256": "90a77c854e8acc0af3812ee161cc2df167c876ace641eb2e343dde60248d4ea0", "stored_at": "2026-11-24T13:00:26+00:00"}
-/

public section

/--
Let $G$ be a [[Definition:Group|group]].
Let $N$ be a [[Definition:Normal Subgroup|normal subgroup]] of $G$.
Let $G / N$ be the [[Definition:Quotient Group|quotient group]] of $G$ by $N$.
Then the [[Definition:Quotient Group|quotient group]] $G / N$ is [[Definition:Abelian Group|abelian]] {{iff}}:
:$\forall x, y \in G: \sqbrk {x, y} \in N$
where $\sqbrk {x, y}$ denotes the [[Definition:Commutator of Group Elements|commutator]] of $x$ and $y$.

Citation: {"source": "ProofWiki, \"Quotient Group is Abelian iff All Commutators in Divisor\"", "url": "https://proofwiki.org/wiki/Quotient_Group_is_Abelian_iff_All_Commutators_in_Divisor", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17126_f43ad18dc8 : ∀ {G : Type*} [Group G] (N : Subgroup G) [N.Normal], (∀ a b : G ⧸ N, a * b = b * a) ↔ ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N := by
  intro G _ N _
  constructor
  · intro h x y
    apply (QuotientGroup.eq_one_iff _).mp
    change (x : G ⧸ N) * (y : G ⧸ N) * (x : G ⧸ N)⁻¹ * (y : G ⧸ N)⁻¹ = 1
    rw [h (x : G ⧸ N) (y : G ⧸ N)]
    group
  · intro h a b
    refine Quotient.inductionOn₂' a b ?_
    intro x y
    change (x : G ⧸ N) * (y : G ⧸ N) = (y : G ⧸ N) * (x : G ⧸ N)
    have hq : (x : G ⧸ N) * (y : G ⧸ N) * (x : G ⧸ N)⁻¹ * (y : G ⧸ N)⁻¹ = 1 :=
      (QuotientGroup.eq_one_iff _).2 (h x y)
    calc
      (x : G ⧸ N) * (y : G ⧸ N) =
          ((x : G ⧸ N) * (y : G ⧸ N) * (x : G ⧸ N)⁻¹ * (y : G ⧸ N)⁻¹) *
            ((y : G ⧸ N) * (x : G ⧸ N)) := by group
      _ = 1 * ((y : G ⧸ N) * (x : G ⧸ N)) := by rw [hq]
      _ = (y : G ⧸ N) * (x : G ⧸ N) := by simp
