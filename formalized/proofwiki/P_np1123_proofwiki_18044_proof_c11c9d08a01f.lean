module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Combination Theorem for Continuous Mappings/Topological Semigroup\"", "url": "https://proofwiki.org/wiki/Combination_Theorem_for_Continuous_Mappings/Topological_Semigroup"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-fum10str.lean"], "exit": 0}, "proof_sha256": "c11c9d08a01f2a92b68561dba5ca22f741a98aaf54583f8a766c6d4754b13f72", "stored_at": "2026-11-24T13:00:39+00:00"}
-/

public section

/--
Let $\struct{S, \tau_{_S}}$ be a [[Definition:Topological Space|topological space]].
Let $\struct{G, *, \tau_{_G}}$ be a [[Definition:Topological Semigroup|topological semigroup]].
Let $\lambda \in G$.
Let $f,g : \struct{S, \tau_{_S}} \to \struct{G, \tau_{_G}}$ be [[Definition:Continuous Mapping on Set|continuous mappings]].
Then the following results hold:
=== [[Combination Theorem for Continuous Mappings/Topological Semigroup/Product Rule|Product Rule]] ===
{{:Combination Theorem for Continuous Mappings/Topological Semigroup/Product Rule}}
=== [[Combination Theorem for Continuous Mappings/Topological Semigroup/Multiple Rule|Multiple Rule]] ===
{{:Combination Theorem for Continuous Mappings/Topological Semigroup/Multiple Rule}}

Citation: {"source": "ProofWiki, \"Combination Theorem for Continuous Mappings/Topological Semigroup\"", "url": "https://proofwiki.org/wiki/Combination_Theorem_for_Continuous_Mappings/Topological_Semigroup", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18044_d4d395c722 : ∀ {S G : Type*} [TopologicalSpace S] [Semigroup G] [TopologicalSpace G] [ContinuousMul G]
  (lam : G) (f g : S → G),
  Continuous f → Continuous g →
    Continuous (fun x => f x * g x) ∧ Continuous (fun x => lam * f x) := by
  intro S G _ _ _ _ lam f g hf hg; exact ⟨hf.mul hg, continuous_const.mul hf⟩
