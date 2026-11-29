module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Ordinals under Addition form Ordered Monoid\"", "url": "https://proofwiki.org/wiki/Ordinals_under_Addition_form_Ordered_Monoid"}
Model: gpt-6-luna
Run ID: chunk-1124-094240-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-fnlk5p9m.lean"], "exit": 0}, "proof_sha256": "0658663cfef04ac55d454c3305d4d33a31caf50eee93485472e783af994ea745", "stored_at": "2026-11-24T15:01:20+00:00"}
-/

public section

/--
$\left({\operatorname{On}, +, \le}\right)$ forms an [[Definition:Ordered Monoid|ordered monoid]], where:
: $\operatorname{On}$ denotes the [[Definition:Ordinal Class|ordinal class]], and
: $+$ denotes [[Definition:Ordinal Addition|ordinal addition]].

Citation: {"source": "ProofWiki, \"Ordinals under Addition form Ordered Monoid\"", "url": "https://proofwiki.org/wiki/Ordinals_under_Addition_form_Ordered_Monoid", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13105_7f86a1406f : (∀ a b c : Ordinal, (a + b) + c = a + (b + c)) ∧ (∀ a : Ordinal, 0 + a = a ∧ a + 0 = a) ∧ (∀ a b c : Ordinal, a ≤ b → (a + c ≤ b + c ∧ c + a ≤ c + b)) := by
  exact ⟨add_assoc, fun a => ⟨zero_add a, add_zero a⟩,
    fun a b c h => ⟨add_le_add_left h c, add_le_add_right h c⟩⟩
