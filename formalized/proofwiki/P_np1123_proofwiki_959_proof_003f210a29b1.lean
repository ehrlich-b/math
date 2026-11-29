module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Superset of Linearly Dependent Set\"", "url": "https://proofwiki.org/wiki/Superset_of_Linearly_Dependent_Set"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-z1cahvzl.lean"], "exit": 0}, "proof_sha256": "003f210a29b178883bfb6adb8e7248538533577451b9492ec6f658eb991ba579", "stored_at": "2026-11-24T16:01:07+00:00"}
-/

public section

/--
Any [[Definition:Set|set]] containing a [[Definition:Linearly Dependent Set|linearly dependent set]] is also [[Definition:Linearly Dependent Set|linearly dependent]].

Citation: {"source": "ProofWiki, \"Superset of Linearly Dependent Set\"", "url": "https://proofwiki.org/wiki/Superset_of_Linearly_Dependent_Set", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_959_98f4ea18a3 : ∀ {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {s t : Set M}, s ⊆ t → ¬ LinearIndependent R (fun x : s => (x : M)) → ¬ LinearIndependent R (fun x : t => (x : M)) := by
  intro R M instR instM instModule s t hst hs ht
  exact hs (ht.comp (Set.inclusion hst) (Set.inclusion_injective hst))
