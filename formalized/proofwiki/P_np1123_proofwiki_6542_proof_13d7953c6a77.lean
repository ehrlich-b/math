module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Top is Unique\"", "url": "https://proofwiki.org/wiki/Top_is_Unique"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6ntdnyvo.lean"], "exit": 0}, "proof_sha256": "13d7953c6a77bb1471145bac991190e0218f64e98d4b6c893006f375d428ce55", "stored_at": "2026-11-24T14:00:27+00:00"}
-/

public section

/--
Let $\struct {S, \vee, \wedge, \preceq}$ be a [[Definition:Lattice|lattice]].
Then $S$ has at most one [[Definition:Top (Lattice Theory)|top]].

Citation: {"source": "ProofWiki, \"Top is Unique\"", "url": "https://proofwiki.org/wiki/Top_is_Unique", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6542_a20773d620 : ∀ {S : Type*} [Lattice S] (a b : S), (∀ x, x ≤ a) → (∀ x, x ≤ b) → a = b := by intro S inst a b ha hb; exact le_antisymm (hb a) (ha b)
