module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Cosine is of Exponential Order Zero\"", "url": "https://proofwiki.org/wiki/Cosine_is_of_Exponential_Order_Zero"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zvxwb55f.lean"], "exit": 0}, "proof_sha256": "fccacffadcc2ee34fac33af6a9fcdb7b7a78d715a4780a3c53302246169f6df9", "stored_at": "2026-11-24T14:00:24+00:00"}
-/

public section

/--
Let $\cos t$ be the [[Definition:Real Cosine Function|cosine of $t$]], where $t \in \R$.
Then $\cos t$ is of [[Definition:Exponential Order to Real Index|exponential order $0$]].

Citation: {"source": "ProofWiki, \"Cosine is of Exponential Order Zero\"", "url": "https://proofwiki.org/wiki/Cosine_is_of_Exponential_Order_Zero", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13147_9ae6c759ff : ∃ M : ℝ, 0 < M ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → |Real.cos t| ≤ M * Real.exp (0 * t) := by
  refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
  intro t ht
  simpa using Real.abs_cos_le_one t
