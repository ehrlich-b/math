module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Condition for Point being in Closure\"", "url": "https://proofwiki.org/wiki/Condition_for_Point_being_in_Closure"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9nz3cslq.lean"], "exit": 0}, "proof_sha256": "e296567dfb8adbb999374dca2e1400ef8973a3aaf74fe0fb27c220a83aef0dc8", "stored_at": "2026-11-24T13:00:31+00:00"}
-/

public section

/--
Let $T$ be a [[Definition:Topological Space|topological space]].
Let $H \subseteq T$.
Let $x \in T$.
Then $x \in H^-$ {{iff}} every [[Definition:Open Set (Topology)|open set]] of $T$ which contains $x$ contains a point in $H$.

Citation: {"source": "ProofWiki, \"Condition for Point being in Closure\"", "url": "https://proofwiki.org/wiki/Condition_for_Point_being_in_Closure", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1428_791b23b505 : ∀ {T : Type*} [TopologicalSpace T] (H : Set T) (x : T), x ∈ closure H ↔ ∀ U : Set T, IsOpen U → x ∈ U → ∃ y, y ∈ U ∧ y ∈ H := by
  intro T inst H x
  rw [mem_closure_iff]
  constructor <;> intro h U hU hx
  · simpa only [Set.Nonempty, Set.mem_inter_iff] using h U hU hx
  · simpa only [Set.Nonempty, Set.mem_inter_iff] using h U hU hx
