module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Subset is Left Compatible with Ordinal Multiplication\"", "url": "https://proofwiki.org/wiki/Subset_is_Left_Compatible_with_Ordinal_Multiplication"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-_ri512_x.lean"], "exit": 0}, "proof_sha256": "f05bbe98070618a216f88607f7e7e2c7266a647213c6343e2e353c737e06d590", "stored_at": "2026-11-24T14:00:36+00:00"}
-/

public section

/--
Let $x, y, z$ be [[Definition:Ordinal|ordinals]].
Then:
:$x \le y \implies \left({z \cdot x}\right) \le \left({z \cdot y}\right)$

Citation: {"source": "ProofWiki, \"Subset is Left Compatible with Ordinal Multiplication\"", "url": "https://proofwiki.org/wiki/Subset_is_Left_Compatible_with_Ordinal_Multiplication", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13101_ba7783c8cf : ∀ x y z : Ordinal, x ≤ y → z * x ≤ z * y :=
  fun _ _ z h => mul_le_mul_right h z
