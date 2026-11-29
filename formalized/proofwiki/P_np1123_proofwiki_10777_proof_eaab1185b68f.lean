module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Matrix Entrywise Addition over Ring is Associative\"", "url": "https://proofwiki.org/wiki/Matrix_Entrywise_Addition_over_Ring_is_Associative"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o7k28lak.lean"], "exit": 0}, "proof_sha256": "eaab1185b68f1746ed20becdad1aa0304a9b4d8e97cf6801a7158f279c322ed4", "stored_at": "2026-11-24T15:01:15+00:00"}
-/

public section

/--
Let $\struct {R, +, \circ}$ be a [[Definition:Ring (Abstract Algebra)|ring]].
Let $\map {\MM_R} {m, n}$ be a [[Definition:Matrix Space|$m \times n$ matrix space]] over $R$.
For $\mathbf A, \mathbf B \in \map {\MM_R} {m, n}$, let $\mathbf A + \mathbf B$ be defined as the [[Definition:Matrix Entrywise Addition over Ring|matrix entrywise sum]] of $\mathbf A$ and $\mathbf B$.
The operation $+$ is [[Definition:Associative Operation|associative]] on $\map {\MM_R} {m, n}$.
That is:
:$\paren {\mathbf A + \mathbf B} + \mathbf C = \mathbf A + \paren {\mathbf B + \mathbf C}$
for all $\mathbf A$, $\mathbf B$ and $\mathbf C$ in $\map {\MM_R} {m, n}$.

Citation: {"source": "ProofWiki, \"Matrix Entrywise Addition over Ring is Associative\"", "url": "https://proofwiki.org/wiki/Matrix_Entrywise_Addition_over_Ring_is_Associative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_10777_4b9aa6065a : ∀ {R : Type*} [Ring R] {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) R), (A + B) + C = A + (B + C) := by
  intros
  ext i j
  exact add_assoc _ _ _
