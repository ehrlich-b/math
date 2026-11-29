module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Composition of Relations is Associative\"", "url": "https://proofwiki.org/wiki/Composition_of_Relations_is_Associative"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-v1rndd6c.lean"], "exit": 0}, "proof_sha256": "7bc90ba9a613e9ccc9743126c0de85089fc6ef5babd66c7dc36eca045d1dd430", "stored_at": "2026-11-24T13:00:29+00:00"}
-/

public section

/--
The [[Definition:Composition of Relations|composition of relations]] is an [[Definition:Associative Operation|associative]] [[Definition:Binary Operation|binary operation]]:
:$\paren {\RR_3 \circ \RR_2} \circ \RR_1 = \RR_3 \circ \paren {\RR_2 \circ \RR_1}$

Citation: {"source": "ProofWiki, \"Composition of Relations is Associative\"", "url": "https://proofwiki.org/wiki/Composition_of_Relations_is_Associative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_68_7bedc8a471 : ∀ {α : Type*} (R₁ R₂ R₃ : α → α → Prop),
  (fun a d => ∃ b, R₁ a b ∧ ∃ c, R₂ b c ∧ R₃ c d) =
    (fun a d => ∃ c, (∃ b, R₁ a b ∧ R₂ b c) ∧ R₃ c d) := by
  intro α R₁ R₂ R₃
  funext a d
  apply propext
  constructor
  · rintro ⟨b, hab, c, hbc, hcd⟩
    exact ⟨c, ⟨b, hab, hbc⟩, hcd⟩
  · rintro ⟨c, ⟨b, hab, hbc⟩, hcd⟩
    exact ⟨b, hab, c, hbc, hcd⟩
