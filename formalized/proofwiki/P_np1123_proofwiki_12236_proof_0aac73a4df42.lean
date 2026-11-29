module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Vector Cross Product satisfies Jacobi Identity\"", "url": "https://proofwiki.org/wiki/Vector_Cross_Product_satisfies_Jacobi_Identity"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-umugrkwt.lean"], "exit": 0}, "proof_sha256": "0aac73a4df42f3229cb93e40de906e1efdcf81d007bcef3fbdb1f88a936185d8", "stored_at": "2026-11-24T15:00:54+00:00"}
-/

public section

/--
Let $\mathbf a, \mathbf b, \mathbf c$ be [[Definition:Vector (Linear Algebra)|vectors]] in $3$ [[Definition:Dimension (Linear Algebra)|dimensional]] [[Definition:Euclidean Space|Euclidean space]].
Let $\times$ denotes the [[Definition:Cross Product|cross product]].
Then:
:$\mathbf a \times \paren {\mathbf b \times \mathbf c} + \mathbf b \times \paren {\mathbf c \times \mathbf a} + \mathbf c \times \paren {\mathbf a \times \mathbf b} = \mathbf 0$
That is, the [[Definition:Cross Product|cross product operation]] satisfies the [[Definition:Jacobi Identity|Jacobi identity]].

Citation: {"source": "ProofWiki, \"Vector Cross Product satisfies Jacobi Identity\"", "url": "https://proofwiki.org/wiki/Vector_Cross_Product_satisfies_Jacobi_Identity", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12236_e1cc076f8d : ∀ (a b c : EuclideanSpace ℝ (Fin 3)), crossProduct a (crossProduct b c) + crossProduct b (crossProduct c a) + crossProduct c (crossProduct a b) = 0 := by
  exact fun a b c => jacobi_cross a b c
