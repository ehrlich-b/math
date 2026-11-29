module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Epimorphism Preserves Semigroups\"", "url": "https://proofwiki.org/wiki/Epimorphism_Preserves_Semigroups"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-dsq3u7km.lean"], "exit": 0}, "proof_sha256": "a44a71346f74d779d7df2630a2c81957172604651e931f3ee7ab3cc95b0db113", "stored_at": "2026-11-24T16:00:55+00:00"}
-/

public section

/--
Let $\left({S, \circ}\right)$ and $\left({T, *}\right)$ be [[Definition:Algebraic Structure|algebraic structures]].
Let $\phi: \left({S, \circ}\right) \to \left({T, *}\right)$ be an [[Definition:Epimorphism (Abstract Algebra)|epimorphism]].
Let $\left({S, \circ}\right)$ be a [[Definition:Semigroup|semigroup]].
Then $\left({T, *}\right)$ is also a [[Definition:Semigroup|semigroup]].

Citation: {"source": "ProofWiki, \"Epimorphism Preserves Semigroups\"", "url": "https://proofwiki.org/wiki/Epimorphism_Preserves_Semigroups", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_374_6385f9b452 : ∀ {S T : Type*} [Semigroup S] [Mul T] (φ : S → T), Function.Surjective φ → (∀ a b : S, φ (a * b) = φ a * φ b) → ∀ x y z : T, (x * y) * z = x * (y * z) := by
  intro S T _ _ φ hsurj hmul x y z
  obtain ⟨a, rfl⟩ := hsurj x
  obtain ⟨b, rfl⟩ := hsurj y
  obtain ⟨c, rfl⟩ := hsurj z
  rw [← hmul a b, ← hmul (a * b) c, ← hmul b c, ← hmul a (b * c), mul_assoc]
