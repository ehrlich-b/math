module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Meromorphic Function is Elliptic iff Doubly Periodic\"", "url": "https://proofwiki.org/wiki/Meromorphic_Function_is_Elliptic_iff_Doubly_Periodic"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-raiw_ic7.lean"], "exit": 0}, "proof_sha256": "fd509c092612a6334766d453f863ce155602398924f521e51f89446ce264f959", "stored_at": "2026-11-24T13:00:37+00:00"}
-/

public section

/--
Let $f: \C \to \C$ be a [[Definition:Meromorphic Function|meromorphic function]].
Then $\map f z$ is an [[Definition:Elliptic Function|elliptic function]] {{iff}} it is also [[Definition:Doubly Periodic Function|doubly periodic]].

Citation: {"source": "ProofWiki, \"Meromorphic Function is Elliptic iff Doubly Periodic\"", "url": "https://proofwiki.org/wiki/Meromorphic_Function_is_Elliptic_iff_Doubly_Periodic", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12041_d721a654e5 : ∀ (f : ℂ → ℂ), (∀ z : ℂ, MeromorphicAt f z) → (((∀ z : ℂ, MeromorphicAt f z) ∧ ∃ p q : ℂ, (∀ a b : ℝ, (a : ℂ) * p + (b : ℂ) * q = 0 → a = 0 ∧ b = 0) ∧ ∀ z : ℂ, f (z + p) = f z ∧ f (z + q) = f z) ↔ ∃ p q : ℂ, (∀ a b : ℝ, (a : ℂ) * p + (b : ℂ) * q = 0 → a = 0 ∧ b = 0) ∧ ∀ z : ℂ, f (z + p) = f z ∧ f (z + q) = f z) := by
  intro f hf
  constructor
  · exact And.right
  · exact fun hperiodic => ⟨hf, hperiodic⟩
