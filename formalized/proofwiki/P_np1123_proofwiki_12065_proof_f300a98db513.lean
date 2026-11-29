module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Up-Complete Product/Lemma 2\"", "url": "https://proofwiki.org/wiki/Up-Complete_Product/Lemma_2"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-kz74xxg9.lean"], "exit": 0}, "proof_sha256": "f300a98db5131a0b2ad558885226ac34212c51f71f9efa365e281b07fb5bd1b3", "stored_at": "2026-11-24T15:00:58+00:00"}
-/

public section

/--
Let $X$ be a [[Definition:Directed Subset|directed subset]] of $S \times T$.
Then
:$\map {\pr_1^\to} X$ and $\map {\pr_2^\to} X$ are [[Definition:Directed Subset|directed]]
where
:$\pr_1$ denotes the [[Definition:First Projection|first projection]] on $S \times T$
:$\pr_2$ denotes the [[Definition:Second Projection|second projection]] on $S \times T$
:$\map {\pr_1^\to} X$ denotes the [[Definition:Image of Subset under Mapping|image]] of $X$ under $\pr_1$

Citation: {"source": "ProofWiki, \"Up-Complete Product/Lemma 2\"", "url": "https://proofwiki.org/wiki/Up-Complete_Product/Lemma_2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12065_6a2e25c51f : ∀ {S T : Type*} [Preorder S] [Preorder T] (X : Set (S × T)), DirectedOn (· ≤ ·) X → DirectedOn (· ≤ ·) (Prod.fst '' X) ∧ DirectedOn (· ≤ ·) (Prod.snd '' X) := by
  intro S T _ _ X h
  constructor <;> intro a ha b hb <;>
    rcases ha with ⟨x, hx, rfl⟩ <;>
    rcases hb with ⟨y, hy, rfl⟩ <;>
    obtain ⟨z, hz, hxz, hyz⟩ := h x hx y hy
  · exact ⟨z.1, ⟨z, hz, rfl⟩, hxz.1, hyz.1⟩
  · exact ⟨z.2, ⟨z, hz, rfl⟩, hxz.2, hyz.2⟩
