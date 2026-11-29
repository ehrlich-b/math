module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Induction on Well-Formed Formulas\"", "url": "https://proofwiki.org/wiki/Induction_on_Well-Formed_Formulas"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9w8c97jb.lean"], "exit": 0}, "proof_sha256": "4cff190c49e042692f2dfa804675c7bfcdc987de8075e58cbc158d7b0e08164f", "stored_at": "2026-11-24T15:01:09+00:00"}
-/

public section

/--
Let $\mathcal F$ be a [[Definition:Formal Language|formal language]] with a [[Definition:Bottom-Up Grammar|bottom-up grammar]].
Let $\Phi$ be a [[Definition:Proposition|proposition]] about the [[Definition:Well-Formed Formula|well-formed formulas]] of $\mathcal F$.
Suppose that $\Phi$ is true for all [[Definition:Letter|letters]] of $\mathcal F$.
Suppose further that every [[Definition:Rule of Formation|rule of formation]] preserves $\Phi$, i.e. when fed [[Definition:Well-Formed Formula|well-formed formulas]] satisfying $\Phi$, it yields new [[Definition:Well-Formed Formula|well-formed formulas]] satisfying $\Phi$.
Then all [[Definition:Well-Formed Formula|well-formed formulas]] of $\mathcal F$ satisfy $\Phi$.

Citation: {"source": "ProofWiki, \"Induction on Well-Formed Formulas\"", "url": "https://proofwiki.org/wiki/Induction_on_Well-Formed_Formulas", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5436_b9c5d57db2 : ∀ (Formula : Type) (Letter WellFormed : Formula → Prop) (Rule : List Formula → Formula → Prop) (Φ : Formula → Prop), (∀ x, Letter x → WellFormed x) → (∀ P : Formula → Prop, (∀ x, Letter x → P x) → (∀ xs y, Rule xs y → (∀ x ∈ xs, P x) → P y) → ∀ x, WellFormed x → P x) → (∀ x, Letter x → Φ x) → (∀ xs y, Rule xs y → (∀ x ∈ xs, WellFormed x ∧ Φ x) → WellFormed y ∧ Φ y) → ∀ x, WellFormed x → Φ x := by
  intro Formula Letter WellFormed Rule Φ hLetterWF hInd hLetterΦ hRule
  have h := hInd (fun x => WellFormed x ∧ Φ x)
    (by intro x hx; exact ⟨hLetterWF x hx, hLetterΦ x hx⟩)
    (by intro xs y hxy hxs; exact hRule xs y hxy hxs)
  intro x hx
  exact (h x hx).2
