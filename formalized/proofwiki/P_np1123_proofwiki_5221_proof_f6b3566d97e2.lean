module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Product of Cardinals is Associative\"", "url": "https://proofwiki.org/wiki/Product_of_Cardinals_is_Associative"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7ojaflwl.lean"], "exit": 0}, "proof_sha256": "f6b3566d97e2be271d7c2773a3960f219a20dcd6ebee3cf136a9705f51c49b0b", "stored_at": "2026-11-24T15:01:09+00:00"}
-/

public section

/--
Let $\mathbf a$, $\mathbf b$ and $\mathbf c$ be [[Definition:Cardinal|cardinals]].
Then:
: $\mathbf a \left({\mathbf b \mathbf c}\right) = \left({\mathbf a \mathbf b}\right) \mathbf c$
where $\mathbf a \mathbf b$ denotes the [[Definition:Product of Cardinals|product]] of $\mathbf a$ and $\mathbf b$.

Citation: {"source": "ProofWiki, \"Product of Cardinals is Associative\"", "url": "https://proofwiki.org/wiki/Product_of_Cardinals_is_Associative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5221_f9ded75da6 : ∀ a b c : Cardinal, a * (b * c) = (a * b) * c := fun a b c => (mul_assoc a b c).symm
