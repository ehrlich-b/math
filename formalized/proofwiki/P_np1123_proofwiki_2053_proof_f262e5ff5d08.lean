module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sigma-Algebra is Delta-Algebra\"", "url": "https://proofwiki.org/wiki/Sigma-Algebra_is_Delta-Algebra"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-wof_kpgg.lean"], "exit": 0}, "proof_sha256": "f262e5ff5d088d2ab348655661dd328014ce6c45f2d46b0a1da2b8b636d6bcac", "stored_at": "2026-11-24T13:00:26+00:00"}
-/

public section

/--
A [[Definition:Sigma-Algebra|$\sigma$-algebra]] is also a [[Definition:Delta-Algebra|$\delta$-algebra]].

Citation: {"source": "ProofWiki, \"Sigma-Algebra is Delta-Algebra\"", "url": "https://proofwiki.org/wiki/Sigma-Algebra_is_Delta-Algebra", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2053_bc1dee19b8 : ∀ {α : Type*} [MeasurableSpace α] (s : ℕ → Set α), (∀ n, MeasurableSet (s n)) → MeasurableSet (⋂ n, s n) := by
  intro α _ s hs
  exact MeasurableSet.iInter hs
