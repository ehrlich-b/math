module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Pointwise Addition on Complex-Valued Functions is Associative\"", "url": "https://proofwiki.org/wiki/Pointwise_Addition_on_Complex-Valued_Functions_is_Associative"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3evqo0xp.lean"], "exit": 0}, "proof_sha256": "b543778c55f0a84e3a81751c8f998153abca41ae949793fd038bf84ff923e467", "stored_at": "2026-11-24T14:00:33+00:00"}
-/

public section

/--
Let $f, g, h: S \to \C$ be [[Definition:Complex-Valued Function|complex-valued functions]].
Let $f + g: S \to \C$ denote the [[Definition:Pointwise Addition of Complex-Valued Functions|pointwise sum of $f$ and $g$]].
Then:
:$\paren {f + g} + h = f + \paren {g + h}$

Citation: {"source": "ProofWiki, \"Pointwise Addition on Complex-Valued Functions is Associative\"", "url": "https://proofwiki.org/wiki/Pointwise_Addition_on_Complex-Valued_Functions_is_Associative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5845_ae45044693 : ∀ {S : Type*} (f g h : S → ℂ), (f + g) + h = f + (g + h) := by
  intro S f g h
  ext x
  exact add_assoc _ _ _
