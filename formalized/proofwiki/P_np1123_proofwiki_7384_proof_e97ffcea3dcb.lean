module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Kernel of Magma Homomorphism is Submagma\"", "url": "https://proofwiki.org/wiki/Kernel_of_Magma_Homomorphism_is_Submagma"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zzxq_zx2.lean"], "exit": 0}, "proof_sha256": "e97ffcea3dcbaa4a287052e59a40ee26267ae9ee941def29f3f74fdd836db773", "stored_at": "2026-11-24T15:01:11+00:00"}
-/

public section

/--
Let $\left({S, *}\right)$ and $\left({T, \circ}\right)$ be [[Definition:Algebraic Structure|algebraic structures]].
Let $\left({T, \circ}\right)$ have an [[Definition:Identity Element|identity]] $e$.
Let $\phi: S \to T$ be a [[Definition:Homomorphism (Abstract Algebra)|magma homomorphism]].
Then the [[Definition:Kernel of Magma Homomorphism|kernel]] of $\phi$ is a [[Definition:Submagma|submagma]] of $\left({S, *}\right)$.
That is:
:$\left({\phi^{-1} \left({e}\right), *}\right)$ is a [[Definition:Submagma|submagma]] of $\left({S, *}\right)$
where $\phi^{-1} \left({e}\right)$ denote the [[Definition:Preimage of Element under Mapping|preimage]] of $e$.

Citation: {"source": "ProofWiki, \"Kernel of Magma Homomorphism is Submagma\"", "url": "https://proofwiki.org/wiki/Kernel_of_Magma_Homomorphism_is_Submagma", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7384_15907ed51e : ∀ {S T : Type*} [Mul S] [Mul T] (e : T), (∀ t : T, e * t = t ∧ t * e = t) → (φ : S → T) → (∀ x y : S, φ (x * y) = φ x * φ y) → ∀ x y : S, φ x = e → φ y = e → φ (x * y) = e := by
  intro S T instS instT e hId φ hφ x y hx hy
  rw [hφ x y, hx, hy, (hId e).1]
