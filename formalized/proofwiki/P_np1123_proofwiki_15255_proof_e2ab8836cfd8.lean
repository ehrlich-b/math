module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Condition for Alexandroff Extension to be T1 Space\"", "url": "https://proofwiki.org/wiki/Condition_for_Alexandroff_Extension_to_be_T1_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-q2griowm.lean"], "exit": 0}, "proof_sha256": "e2ab8836cfd80cafcead7a64081158b0ef90b7893bf7bc1292f9a240962b23d1", "stored_at": "2026-11-24T14:00:24+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Non-Empty Set|non-empty]] [[Definition:Topological Space|topological space]].
Let $p$ be a [[Definition:New Element|new element]] not in $S$.
Let $S^* := S \cup \set p$.
Let $T^* = \struct {S^*, \tau^*}$ be the [[Definition:Alexandroff Extension|Alexandroff extension]] on $S$.
Then $T^*$ is a [[Definition:Fréchet Space (Topology)|$T_1$ (Fréchet) space]] {{iff}} $T$ is a [[Definition:Fréchet Space (Topology)|$T_1$ (Fréchet) space]].

Citation: {"source": "ProofWiki, \"Condition for Alexandroff Extension to be T1 Space\"", "url": "https://proofwiki.org/wiki/Condition_for_Alexandroff_Extension_to_be_T1_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15255_39e4271fa8 : ∀ (α : Type*) [TopologicalSpace α] [Nonempty α], T1Space (OnePoint α) ↔ T1Space α := by
  intro α _ _
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    exact (OnePoint.isClosed_image_coe.mp
      (by simpa only [Set.image_singleton] using h.t1 (x : OnePoint α))).1
  · intro h
    refine ⟨fun z => ?_⟩
    induction z using OnePoint.rec
    · exact OnePoint.isClosed_infty
    · rw [← Set.image_singleton, OnePoint.isClosed_image_coe]
      exact ⟨h.t1 _, isCompact_singleton⟩
