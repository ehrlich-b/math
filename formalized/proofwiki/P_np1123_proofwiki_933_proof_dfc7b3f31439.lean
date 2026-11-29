module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Submodule Test\"", "url": "https://proofwiki.org/wiki/Submodule_Test"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8bkxk1wg.lean"], "exit": 0}, "proof_sha256": "dfc7b3f31439442a12ced8bb0792129d634706b84c7fb70b859969371cb85419", "stored_at": "2026-11-24T15:01:13+00:00"}
-/

public section

/--
Let $\left({G, +, \circ}\right)_R$ be a [[Definition:Unitary Module|unitary $R$-module]].
Let $H$ be a [[Definition:Empty Set|non-empty]] [[Definition:Subset|subset]] of $G$.
Then $\left({H, +, \circ}\right)_R$ is a [[Definition:Submodule|submodule]] of $G$ iff:
:$\forall x, y \in H: \forall \lambda \in R: x + y \in H, \lambda \circ x \in H$

Citation: {"source": "ProofWiki, \"Submodule Test\"", "url": "https://proofwiki.org/wiki/Submodule_Test", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_933_abacac6a76 : ∀ (R G : Type*) [Ring R] [AddCommGroup G] [Module R G] (H : Set G), H.Nonempty → ((∃ S : Submodule R G, (S : Set G) = H) ↔ (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) ∧ (∀ r : R, ∀ x ∈ H, r • x ∈ H)) := by
  intro R G _ _ _ H hne
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨fun x hx y hy => S.add_mem hx hy, fun r x hx => S.smul_mem r hx⟩
  · rintro ⟨hadd, hsmul⟩
    rcases hne with ⟨a, ha⟩
    refine ⟨{ carrier := H
              zero_mem' := by simpa using hsmul 0 a ha
              add_mem' := fun {x y} hx hy => hadd x hx y hy
              smul_mem' := hsmul }, rfl⟩
