module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Left and Right Inverses of Mapping are Inverse Mapping\"", "url": "https://proofwiki.org/wiki/Left_and_Right_Inverses_of_Mapping_are_Inverse_Mapping"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-i34scp9r.lean"], "exit": 0}, "proof_sha256": "e71e5fa7d29724bfb97dc7f0985c06e5facaa501e78d843bc7c4568cc393dad8", "stored_at": "2026-11-24T15:01:07+00:00"}
-/

public section

/--
Let $f: S \to T$ be a [[Definition:Mapping|mapping]] such that:
:$(1): \quad \exists g_1: T \to S: g_1 \circ f = I_S$
:$(2): \quad \exists g_2: T \to S: f \circ g_2 = I_T$
Then:
: $g_1 = g_2 = f^{-1}$
where $f^{-1}$ is the [[Definition:Inverse Mapping|inverse]] of $f$.

Citation: {"source": "ProofWiki, \"Left and Right Inverses of Mapping are Inverse Mapping\"", "url": "https://proofwiki.org/wiki/Left_and_Right_Inverses_of_Mapping_are_Inverse_Mapping", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4378_f6b3760f54 : ∀ {S T : Type*} (f : S → T) (g₁ g₂ : T → S), Function.LeftInverse g₁ f → Function.RightInverse g₂ f → g₁ = g₂ := by
  intro S T f g₁ g₂ h₁ h₂
  funext y
  exact (congrArg g₁ (h₂ y).symm).trans (h₁ (g₂ y))
