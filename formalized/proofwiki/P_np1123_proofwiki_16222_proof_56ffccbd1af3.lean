module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Combination Theorem for Sequences/Normed Division Ring/Product Rule/Proof 2\"", "url": "https://proofwiki.org/wiki/Combination_Theorem_for_Sequences/Normed_Division_Ring/Product_Rule/Proof_2"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zxuis428.lean"], "exit": 0}, "proof_sha256": "56ffccbd1af3a0b74288dc7f5dad4728a1b80e34c76eee253a9cca597830f49b", "stored_at": "2026-11-24T13:00:26+00:00"}
-/

public section

/--
Let $\struct {R, \norm {\,\cdot\,} }$ be a [[Definition:Normed Division Ring|normed division ring]].
Let $\sequence {x_n}$ and $\sequence {y_n}$ be [[Definition:Sequence|sequences in $R$]].
Let $\sequence {x_n}$ and $\sequence {y_n}$ be [[Definition:Convergent Sequence in Normed Division Ring|convergent in the norm]] $\norm {\,\cdot\,}$ to the following [[Definition:Limit of Sequence (Normed Division Ring)|limits]]:
:$\displaystyle \lim_{n \mathop \to \infty} x_n = l$
:$\displaystyle \lim_{n \mathop \to \infty} y_n = m$
Then:
{{:Combination Theorem for Sequences/Normed Division Ring/Product Rule}}

Citation: {"source": "ProofWiki, \"Combination Theorem for Sequences/Normed Division Ring/Product Rule/Proof 2\"", "url": "https://proofwiki.org/wiki/Combination_Theorem_for_Sequences/Normed_Division_Ring/Product_Rule/Proof_2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16222_0373a4c476 : ∀ {R : Type*} [NormedDivisionRing R] (x y : ℕ → R) (l m : R),
  Filter.Tendsto x atTop (nhds l) →
  Filter.Tendsto y atTop (nhds m) →
  Filter.Tendsto (fun n => x n * y n) atTop (nhds (l * m)) := by intro R _ x y l m hx hy; exact hx.mul hy
