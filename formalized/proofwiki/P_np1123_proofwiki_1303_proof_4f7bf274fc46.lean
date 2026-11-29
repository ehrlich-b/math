module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence of Non-Measurable Subset of Real Numbers\"", "url": "https://proofwiki.org/wiki/Existence_of_Non-Measurable_Subset_of_Real_Numbers"}
Model: gpt-6-luna
Run ID: chunk-1124-062703-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-jd6fvm7o.lean"], "exit": 0}, "proof_sha256": "4f7bf274fc46e2fa1493ea91172028b8ab6b82ce53dfa173912eb3ed5ad419c1", "stored_at": "2026-11-24T12:00:45+00:00"}
-/

public section

/--
There exists a [[Definition:Subset|subset]] of the [[Definition:Real Number|real numbers]] which is not [[Definition:Measurable Set|measurable]].

Citation: {"source": "ProofWiki, \"Existence of Non-Measurable Subset of Real Numbers\"", "url": "https://proofwiki.org/wiki/Existence_of_Non-Measurable_Subset_of_Real_Numbers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1303_ce2e932dd9 : ∃ s : Set ℝ, ¬ MeasurableSet s := by
  classical
  let b := MeasurableSpace.countableGeneratingSet ℝ
  have hbc : Cardinal.mk b ≤ Cardinal.continuum := by
    have hb : Countable b := MeasurableSpace.countable_countableGeneratingSet.to_subtype
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
  have hcard : Cardinal.mk {s : Set ℝ // MeasurableSet s} ≤ Cardinal.continuum := by
    rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := ℝ)]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum hbc
  by_contra h
  push Not at h
  have hle : Cardinal.mk (Set ℝ) ≤ Cardinal.mk {s : Set ℝ // MeasurableSet s} :=
    Cardinal.mk_le_of_injective (f := fun s : Set ℝ => (⟨s, h s⟩ : {s : Set ℝ // MeasurableSet s}))
      (fun _ _ e => congrArg Subtype.val e)
  have hlt : Cardinal.continuum < Cardinal.mk (Set ℝ) := by
    rw [Cardinal.mk_set, Cardinal.mk_real]
    exact Cardinal.cantor _
  exact hlt.2 (hle.trans hcard)
