module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Product of Increasing Positive Functions is Increasing\"", "url": "https://proofwiki.org/wiki/Product_of_Increasing_Positive_Functions_is_Increasing"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ittnx45s.lean"], "exit": 0}, "proof_sha256": "e84527bb0bed916e19e3ff74af9326806567b0e1cb42ad0a6c4075bcf74e1889", "stored_at": "2026-11-24T13:00:37+00:00"}
-/

public section

/--
Let $f$ and $g$ be [[Definition:Real Function|real functions]] defined on an [[Definition:Real Interval|interval]] $I$.
Let $f$ and $g$ be [[Definition:Increasing Mapping|increasing]] and [[Definition:Positive Real Function|positive]] on $I$.
Then the [[Definition:Pointwise Multiplication of Real-Valued Functions|product]] $f g$ is [[Definition:Increasing Mapping|increasing]] on $I$.

Citation: {"source": "ProofWiki, \"Product of Increasing Positive Functions is Increasing\"", "url": "https://proofwiki.org/wiki/Product_of_Increasing_Positive_Functions_is_Increasing", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12395_ce2b37f3df : ∀ (I : Set ℝ), Set.OrdConnected I → ∀ (f g : ℝ → ℝ), (∀ x ∈ I, ∀ y ∈ I, x ≤ y → f x ≤ f y) → (∀ x ∈ I, ∀ y ∈ I, x ≤ y → g x ≤ g y) → (∀ x ∈ I, 0 < f x) → (∀ x ∈ I, 0 < g x) → ∀ x ∈ I, ∀ y ∈ I, x ≤ y → f x * g x ≤ f y * g y := by
  intro I hI f g hf hg hfp hgp x hx y hy hxy
  exact (mul_le_mul_of_nonneg_right (hf x hx y hy hxy) (le_of_lt (hgp x hx))).trans
    (mul_le_mul_of_nonneg_left (hg x hx y hy hxy) (le_of_lt (hfp y hy)))
