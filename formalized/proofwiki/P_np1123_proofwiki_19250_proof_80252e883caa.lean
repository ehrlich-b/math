module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Determinant of Upper Triangular Matrix\"", "url": "https://proofwiki.org/wiki/Determinant_of_Upper_Triangular_Matrix"}
Model: gpt-6-luna
Run ID: chunk-1124-095450-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-odsuj4nu.lean"], "exit": 0}, "proof_sha256": "80252e883caaf11768c80443e43555e57b0fd02930fb285a58d9d91d01462038", "stored_at": "2026-11-24T16:01:03+00:00"}
-/

public section

/--
Let $\mathbf T_n$ be an [[Definition:Upper Triangular Matrix|upper triangular matrix]] of [[Definition:Order of Square Matrix|order $n$]].
Let $\map \det {\mathbf T_n}$ be the [[Definition:Determinant of Matrix|determinant]] of $\mathbf T_n$.
Then $\map \det {\mathbf T_n}$ is equal to the product of all the [[Definition:Diagonal Element|diagonal elements]] of $\mathbf T_n$.
That is:
:$\displaystyle \map \det {\mathbf T_n} = \prod_{k \mathop = 1}^n a_{k k}$

Citation: {"source": "ProofWiki, \"Determinant of Upper Triangular Matrix\"", "url": "https://proofwiki.org/wiki/Determinant_of_Upper_Triangular_Matrix", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_19250_e839b0a6bf : ∀ {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] (T : Matrix ι ι R), T.IsUpperTriangular → Matrix.det T = ∏ i, T i i := by
  intro _ _ _ _ _ T h
  exact Matrix.det_of_isUpperTriangular h
