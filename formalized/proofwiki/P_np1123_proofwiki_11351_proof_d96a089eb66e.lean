module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closure of Dense-in-itself is Dense-in-itself in T1 Space\"", "url": "https://proofwiki.org/wiki/Closure_of_Dense-in-itself_is_Dense-in-itself_in_T1_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-uxltyb49.lean"], "exit": 0}, "proof_sha256": "d96a089eb66e36e2683d3e3cb226e01da44f6e3fedc486a5fe33145375e7b994", "stored_at": "2026-11-24T16:01:00+00:00"}
-/

public section

/--
Let $T$ be a [[Definition:T1 Space|$T_1$]] [[Definition:Topological Space|topological space]].
Let $A \subseteq T$.
Let $A$ be [[Definition:Dense-in-itself|dense-in-itself]].
Then the [[Definition:Closure (Topology)|closure]] $A^-$ of $A$ is also [[Definition:Dense-in-itself|dense-in-itself]].

Citation: {"source": "ProofWiki, \"Closure of Dense-in-itself is Dense-in-itself in T1 Space\"", "url": "https://proofwiki.org/wiki/Closure_of_Dense-in-itself_is_Dense-in-itself_in_T1_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11351_0274eb1d73 : ∀ (X : Type*) [TopologicalSpace X] [T1Space X] (A : Set X),
    (∀ x ∈ A, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ y, y ∈ A ∧ y ≠ x ∧ y ∈ U) →
    ∀ x ∈ closure A, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ y, y ∈ closure A ∧ y ≠ x ∧ y ∈ U := by
  intro X _ _ A hA x hx U hUo hxU
  by_cases hxa : x ∈ A
  · obtain ⟨y, hyA, hyx, hyU⟩ := hA x hxa U hUo hxU
    exact ⟨y, subset_closure hyA, hyx, hyU⟩
  · rcases (mem_closure_iff.mp hx U hUo hxU) with ⟨y, hyU, hyA⟩
    exact ⟨y, subset_closure hyA, by
      intro h
      apply hxa
      simpa [h] using hyA, hyU⟩
