module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Power to Characteristic Power of Field is Monomorphism\"", "url": "https://proofwiki.org/wiki/Power_to_Characteristic_Power_of_Field_is_Monomorphism"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-n9q77kl5.lean"], "exit": 0}, "proof_sha256": "67a9ef55e83dedf0d1bb2f51e8f2b60744fbe786a2791dd71eae981a9b802837", "stored_at": "2026-11-24T13:00:27+00:00"}
-/

public section

/--
Let $F$ be a [[Definition:Field (Abstract Algebra)|field]] whose [[Definition:Characteristic of Ring|characteristic]] is $p$ where $p \ne 0$.
Let $n \in \Z_{\ge 0}$ be any [[Definition:Positive Integer|positive integer]].
Let $\phi_n: F \to F$ be the [[Definition:Mapping|mapping]] on $F$ defined as:
:$\forall x \in F: \map {\phi_n} x = x^{p^n}$
Then $\phi_n$ is a [[Definition:Field Monomorphism|(field) monomorphism]].

Citation: {"source": "ProofWiki, \"Power to Characteristic Power of Field is Monomorphism\"", "url": "https://proofwiki.org/wiki/Power_to_Characteristic_Power_of_Field_is_Monomorphism", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3718_8fc0c44eac : ∀ (F : Type*) [Field F] (p n : ℕ) [CharP F p], p ≠ 0 → 0 < n → ∃ φ : F →+* F, (∀ x : F, φ x = x ^ (p ^ n)) ∧ Function.Injective φ := by
  intro F _ p n _ hp hn
  have hexp : ExpChar F p := ExpChar.prime (CharP.char_prime_of_ne_zero F hp)
  refine ⟨@iterateFrobenius F inferInstance p n hexp, ?_, ?_⟩
  · intro x
    rfl
  · exact @iterateFrobenius_inj F inferInstance inferInstance p n hexp
