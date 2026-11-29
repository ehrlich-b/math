module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Linearly Independent Set is Basis iff of Same Cardinality as Dimension\"", "url": "https://proofwiki.org/wiki/Linearly_Independent_Set_is_Basis_iff_of_Same_Cardinality_as_Dimension"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-499nldko.lean"], "exit": 0}, "proof_sha256": "e6f339713fdfdcaf5655166f74f042e1f4d26da7c2358093d71f9720a6558296", "stored_at": "2026-11-24T14:00:37+00:00"}
-/

public section

/--
$H$ is a [[Definition:Basis of Vector Space|basis]] for $E$ {{iff}} it contains exactly $n$ [[Definition:Element|elements]].

Citation: {"source": "ProofWiki, \"Linearly Independent Set is Basis iff of Same Cardinality as Dimension\"", "url": "https://proofwiki.org/wiki/Linearly_Independent_Set_is_Basis_iff_of_Same_Cardinality_as_Dimension", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16802_4c2eafb54b : ∀ (K : Type*) [Field K] (E : Type*) [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] (n : ℕ), Module.finrank K E = n →
  ∀ (H : Finset E), LinearIndependent K (fun x : H => (x : E)) →
    (Submodule.span K (↑H : Set E) = ⊤ ↔ H.card = n) := by
  intro K _ E _ _ _ n hn H hli
  classical
  have hrange : Set.range (fun x : H => (x : E)) = (↑H : Set E) := by
    simp only [Subtype.range_coe_subtype]
    rfl
  have hdim : Module.finrank K (Submodule.span K (↑H : Set E)) = H.card := by
    rw [← hrange]
    simpa using (finrank_span_eq_card hli)
  constructor
  · intro hs
    rw [hs, finrank_top] at hdim
    exact hdim.symm.trans hn
  · intro hc
    apply Submodule.eq_top_iff_finrank_eq.mpr
    rw [hdim, hc, hn]
