module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Field Norm of Quaternion is Multiplicative\"", "url": "https://proofwiki.org/wiki/Field_Norm_of_Quaternion_is_Multiplicative"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5i7j2act.lean"], "exit": 0}, "proof_sha256": "3064618357484d497508390f9dab6ff3301a921cc4889c78e38097f92d5ecdef", "stored_at": "2026-11-24T15:00:58+00:00"}
-/

public section

/--
Let $\mathbf x$ be a [[Definition:Quaternion|quaternion]].
Let $\overline {\mathbf x}$ be the [[Definition:Conjugate Quaternion|conjugate]] of $\mathbf x$.
The [[Definition:Field Norm of Quaternion|field norm]] of $\mathbf x$:
:$\map n {\mathbf x} := \size {\mathbf x \overline {\mathbf x} }$
is a [[Definition:Multiplicative Arithmetic Function|multiplicative function]].

Citation: {"source": "ProofWiki, \"Field Norm of Quaternion is Multiplicative\"", "url": "https://proofwiki.org/wiki/Field_Norm_of_Quaternion_is_Multiplicative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12162_57cd4d22c5 : ∀ x y : Quaternion ℝ, |((x * y) * star (x * y)).re| = |(x * star x).re| * |(y * star y).re| := by
  intro x y
  simp only [← Quaternion.normSq_def]
  rw [abs_of_nonneg (Quaternion.normSq_nonneg (a := x * y)),
    abs_of_nonneg (Quaternion.normSq_nonneg (a := x)),
    abs_of_nonneg (Quaternion.normSq_nonneg (a := y)), map_mul]
