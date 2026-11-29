module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Axiom of Choice Implies Axiom of Dependent Choice\"", "url": "https://proofwiki.org/wiki/Axiom_of_Choice_Implies_Axiom_of_Dependent_Choice"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["Classical.choice"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zzokds91.lean"], "exit": 0}, "proof_sha256": "e406c7a0d4022e520b3ac09ca4a91b46fc6aa703f51a8c70e9280a2960382164", "stored_at": "2026-11-24T14:00:26+00:00"}
-/

public section

/--
The [[Axiom:Axiom of Choice|axiom of choice]] implies the [[Axiom:Axiom of Dependent Choice|axiom of dependent choice]].

Citation: {"source": "ProofWiki, \"Axiom of Choice Implies Axiom of Dependent Choice\"", "url": "https://proofwiki.org/wiki/Axiom_of_Choice_Implies_Axiom_of_Dependent_Choice", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4647_c592dc6095 : (∀ {α : Type u} {β : α → Type v}, (∀ a, Nonempty (β a)) → Nonempty (∀ a, β a)) → ∀ {α : Type u} (r : α → α → Prop), (∀ x, ∃ y, r x y) → ∀ x₀, ∃ f : ℕ → α, f 0 = x₀ ∧ ∀ n, r (f n) (f (n + 1)) := by
  intro _ α r hr x₀
  classical
  let f : ℕ → α := Nat.rec x₀ (fun _ a => Classical.choose (hr a))
  refine ⟨f, rfl, ?_⟩
  intro n
  simpa [f] using Classical.choose_spec (hr (f n))
