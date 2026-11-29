module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Bounds for Weierstrass Elementary Factors\"", "url": "https://proofwiki.org/wiki/Bounds_for_Weierstrass_Elementary_Factors"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-xw80jq76.lean"], "exit": 0}, "proof_sha256": "b9b74e352a684e9e75027fd7d3627f125207d815f92f0beef31c1afe843e3d82", "stored_at": "2026-11-24T12:00:33+00:00"}
-/

public section

/--
Let $E_p: \C \to \C$ denote the $p$th [[Definition:Weierstrass Elementary Factor|Weierstrass elementary factor]]:
:$\map {E_p} z = \begin{cases} 1 - z & : p = 0 \\
\paren {1 - z} \map \exp {z + \dfrac {z^2} 2 + \cdots + \dfrac {z^p} p} & : \text{otherwise}\end{cases}$
Let $z \in \C$.

Citation: {"source": "ProofWiki, \"Bounds for Weierstrass Elementary Factors\"", "url": "https://proofwiki.org/wiki/Bounds_for_Weierstrass_Elementary_Factors", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14008_7a180a877e : ∀ (p : ℕ), ∃ Eₚ : ℂ → ℂ, ∀ (z : ℂ),
    Eₚ z = if p = 0 then 1 - z else
      (1 - z) * Complex.exp (Finset.sum (Finset.Icc 1 p) (fun k => z ^ k / (k : ℂ))) := by
  intro p
  exact ⟨fun z => if p = 0 then 1 - z else
    (1 - z) * Complex.exp (Finset.sum (Finset.Icc 1 p) (fun k => z ^ k / (k : ℂ))), fun z => rfl⟩
