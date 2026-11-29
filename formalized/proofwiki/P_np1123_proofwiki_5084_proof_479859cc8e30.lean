module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Biconditional is Commutative\"", "url": "https://proofwiki.org/wiki/Biconditional_is_Commutative"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-nu_qhjz9.lean"], "exit": 0}, "proof_sha256": "479859cc8e30b7834c1251b7ddaa68d51b5cc934c83a62cb4ca50799bced39de", "stored_at": "2026-11-24T15:01:08+00:00"}
-/

public section

/--
==== [[Biconditional is Commutative/Formulation 1|Formulation 1]] ====
{{:Biconditional is Commutative/Formulation 1}}
==== [[Biconditional is Commutative/Formulation 2|Formulation 2]] ====
{{:Biconditional is Commutative/Formulation 2}}

Citation: {"source": "ProofWiki, \"Biconditional is Commutative\"", "url": "https://proofwiki.org/wiki/Biconditional_is_Commutative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5084_bcf1fa5013 : ∀ p q : Prop, (p ↔ q) ↔ (q ↔ p) := by
  intro p q
  constructor <;> intro h <;> exact h.symm
