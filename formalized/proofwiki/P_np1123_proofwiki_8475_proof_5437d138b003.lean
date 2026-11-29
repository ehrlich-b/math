module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Closure of Intersection and Symmetric Difference imply Closure of Set Difference\"", "url": "https://proofwiki.org/wiki/Closure_of_Intersection_and_Symmetric_Difference_imply_Closure_of_Set_Difference"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-qn_do4b4.lean"], "exit": 0}, "proof_sha256": "5437d138b003f3b511774109079b5927c088f5811aed9e1ff5ff97891ad01bfa", "stored_at": "2026-11-24T16:00:57+00:00"}
-/

public section

/--
Let $\mathcal R$ be a [[Definition:System of Sets|system of sets]] such that for all $A, B \in \mathcal R$:
: $(1): \quad A \cap B \in \mathcal R$
: $(2): \quad A * B \in \mathcal R$
where $\cap$ denotes [[Definition:Set Intersection|set intersection]] and $*$ denotes [[Definition:Symmetric Difference|set symmetric difference]].
Then:
:$\forall A, B \in \mathcal R: A \setminus B \in \mathcal R$
where $\setminus$ denotes [[Definition:Set Difference|set difference]].

Citation: {"source": "ProofWiki, \"Closure of Intersection and Symmetric Difference imply Closure of Set Difference\"", "url": "https://proofwiki.org/wiki/Closure_of_Intersection_and_Symmetric_Difference_imply_Closure_of_Set_Difference", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8475_5aff7f2a92 : ∀ {α : Type*} (R : Set (Set α)),
    (∀ A B : Set α, A ∈ R → B ∈ R → A ∩ B ∈ R) →
    (∀ A B : Set α, A ∈ R → B ∈ R → (A \ B) ∪ (B \ A) ∈ R) →
    ∀ A B : Set α, A ∈ R → B ∈ R → A \ B ∈ R := by
  intro α R hcap hsym A B hA hB
  have hinter : A ∩ ((A \ B) ∪ (B \ A)) ∈ R :=
    hcap A ((A \ B) ∪ (B \ A)) hA (hsym A B hA hB)
  convert hinter using 1
  ext x
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
