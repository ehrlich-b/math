module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Image of Interval by Continuous Function is Interval\"", "url": "https://proofwiki.org/wiki/Image_of_Interval_by_Continuous_Function_is_Interval"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zw6ym2gx.lean"], "exit": 0}, "proof_sha256": "8f6b1454fe897f59a009152716d85bf6c031d911177dda378a46ea45aeb25bc9", "stored_at": "2026-11-24T14:00:36+00:00"}
-/

public section

/--
Let $I$ be a [[Definition:Real Interval|real interval]].
Let $f: I \to \R$ be a [[Definition:Continuous on Interval|continuous]] [[Definition:Real Function|real function]].
Then the [[Definition:Image of Mapping|image]] of $f$ is a [[Definition:Real Interval|real interval]].

Citation: {"source": "ProofWiki, \"Image of Interval by Continuous Function is Interval\"", "url": "https://proofwiki.org/wiki/Image_of_Interval_by_Continuous_Function_is_Interval", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1238_0415968062 : ∀ (I : Set ℝ), (∀ ⦃a b : ℝ⦄, a ∈ I → b ∈ I → ∀ ⦃x : ℝ⦄, a ≤ x → x ≤ b → x ∈ I) → ∀ (f : I → ℝ), Continuous f → (∀ ⦃a b : ℝ⦄, a ∈ Set.range f → b ∈ Set.range f → ∀ ⦃x : ℝ⦄, a ≤ x → x ≤ b → x ∈ Set.range f) := by
  intro I hI f hf a b ha hb x hax hxb
  have hIord : I.OrdConnected := Set.ordConnected_iff.mpr fun u hu v hv _ z hz =>
    hI hu hv hz.1 hz.2
  let hspace : PreconnectedSpace I := Subtype.preconnectedSpace hIord.isPreconnected
  rcases ha with ⟨u, hu⟩
  rcases hb with ⟨v, hv⟩
  have hiv := @intermediate_value_univ I ℝ inferInstance inferInstance inferInstance inferInstance
    hspace u v f hf
  exact hiv ⟨by simpa [hu] using hax, by simpa [hv] using hxb⟩
