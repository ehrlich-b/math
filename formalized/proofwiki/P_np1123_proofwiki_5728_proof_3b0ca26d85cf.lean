module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cofinal Limit Ordinals\"", "url": "https://proofwiki.org/wiki/Cofinal_Limit_Ordinals"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4z4k7up5.lean"], "exit": 0}, "proof_sha256": "3b0ca26d85cfcf9fa45bb39ead722a3ef77185da02af782cb7f32c7932b70cf9", "stored_at": "2026-11-24T15:01:21+00:00"}
-/

public section

/--
Let $x$ and $y$ be [[Definition:Ordinal|ordinals]].
Let $\operatorname{cof}$ denote the [[Definition:Cofinal Relation on Ordinals|cofinal relation]].
Let $K_{II}$ denote the class of all [[Definition:Limit Ordinal|limit ordinals]].
Then:
:$\operatorname{cof} \left({ x,y }\right) \implies \left({ x \in K_{II} \iff y \in K_{II} }\right)$

Citation: {"source": "ProofWiki, \"Cofinal Limit Ordinals\"", "url": "https://proofwiki.org/wiki/Cofinal_Limit_Ordinals", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5728_b0eee0c6f0 : ∀ x y : Ordinal, x.cof = y.cof → ((0 < x ∧ ∀ z : Ordinal, z < x → z + 1 < x) ↔ (0 < y ∧ ∀ z : Ordinal, z < y → z + 1 < y)) := by
  intro x y h
  have hc (o : Ordinal) :
      (0 < o ∧ ∀ z : Ordinal, z < o → z + 1 < o) ↔ 1 < o.cof := by
    rw [Ordinal.one_lt_cof_iff, Ordinal.isSuccLimit_iff,
      Order.isSuccPrelimit_iff_succ_lt]
    simp only [pos_iff_ne_zero, Order.succ_eq_add_one]
  rw [hc x, hc y, h]
