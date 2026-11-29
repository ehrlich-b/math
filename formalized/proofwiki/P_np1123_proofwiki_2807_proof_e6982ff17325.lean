module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Regular Space is Semiregular Space\"", "url": "https://proofwiki.org/wiki/Regular_Space_is_Semiregular_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-58zt4tr3.lean"], "exit": 0}, "proof_sha256": "e6982ff17325552a797653e5884fc7e96075103c40afa0c4e2a80557ea7fc464", "stored_at": "2026-11-24T15:01:04+00:00"}
-/

public section

/--
Let $\struct {S, \tau}$ be a [[Definition:Regular Space|regular space]].
Then $\struct {S, \tau}$ is also a [[Definition:Semiregular Space|semiregular space]].

Citation: {"source": "ProofWiki, \"Regular Space is Semiregular Space\"", "url": "https://proofwiki.org/wiki/Regular_Space_is_Semiregular_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2807_b6bf459c80 : ∀ (S : Type*) [TopologicalSpace S] [RegularSpace S], ∀ U : Set S, IsOpen U → ∀ x ∈ U, ∃ V : Set S, IsOpen V ∧ x ∈ V ∧ interior (closure V) = V ∧ V ⊆ U := by
  intro S _ _ U hU x hx
  obtain ⟨W, ⟨hxW, hWopen⟩, hWcl⟩ :=
    (hasBasis_opens_closure x).mem_iff.mp (hU.mem_nhds hx)
  refine ⟨interior (closure W), isOpen_interior, hWopen.subset_interior_closure hxW,
    interior_closure_idem, interior_subset.trans hWcl⟩
