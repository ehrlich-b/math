module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Isometry of Metric Spaces is Equivalence Relation\"", "url": "https://proofwiki.org/wiki/Isometry_of_Metric_Spaces_is_Equivalence_Relation"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-cm64jmy_.lean"], "exit": 0}, "proof_sha256": "b7627ebdf5432c697b181297b3ac6813e5a51f216bdbceacaa702c689021ee5e", "stored_at": "2026-11-24T13:00:25+00:00"}
-/

public section

/--
Let $M_1$ and $M_2$ be [[Definition:Metric Space|metric spaces]].
Let $M_1 \sim M_2$ denote that $M_1$ and $M_2$ are [[Definition:Isometric Metric Spaces|isometric]].
The relation $\sim$ is an [[Definition:Equivalence Relation|equivalence relation]].

Citation: {"source": "ProofWiki, \"Isometry of Metric Spaces is Equivalence Relation\"", "url": "https://proofwiki.org/wiki/Isometry_of_Metric_Spaces_is_Equivalence_Relation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10711_deb0754198 : ∀ (M₁ M₂ M₃ : Type*) [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃], Nonempty (M₁ ≃ᵢ M₁) ∧ (Nonempty (M₁ ≃ᵢ M₂) → Nonempty (M₂ ≃ᵢ M₁)) ∧ (Nonempty (M₁ ≃ᵢ M₂) → Nonempty (M₂ ≃ᵢ M₃) → Nonempty (M₁ ≃ᵢ M₃)) := by
  intro M₁ M₂ M₃
  exact ⟨⟨IsometryEquiv.refl M₁⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
