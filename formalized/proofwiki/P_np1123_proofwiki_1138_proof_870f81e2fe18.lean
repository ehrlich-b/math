module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Combination Theorem for Sequences/Real\"", "url": "https://proofwiki.org/wiki/Combination_Theorem_for_Sequences/Real"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-fzom7xd8.lean"], "exit": 0}, "proof_sha256": "870f81e2fe18f5e2e7ad343a8aea04b9a5bbc40e06e4b38f0157e7e93020f058", "stored_at": "2026-11-24T16:01:12+00:00"}
-/

public section

/--
Let $\sequence {x_n}$ and $\sequence {y_n}$ be [[Definition:Real Sequence|sequences in $\R$]].
Let $\sequence {x_n}$ and $\sequence {y_n}$ be [[Definition:Convergent Real Sequence|convergent]] to the following [[Definition:Limit of Real Sequence|limits]]:
:$\displaystyle \lim_{n \mathop \to \infty} x_n = l$
:$\displaystyle \lim_{n \mathop \to \infty} y_n = m$
Let $\lambda, \mu \in \R$.
Then the following results hold:
=== [[Combination Theorem for Sequences/Real/Sum Rule|Sum Rule]] ===
{{:Combination Theorem for Sequences/Real/Sum Rule}}
=== [[Combination Theorem for Sequences/Real/Difference Rule|Difference Rule]] ===
{{:Combination Theorem for Sequences/Real/Difference Rule}}
=== [[Combination Theorem for Sequences/Real/Multiple Rule|Multiple Rule]] ===
{{:Combination Theorem for Sequences/Real/Multiple Rule}}
=== [[Combination Theorem for Sequences/Real/Combined Sum Rule|Combined Sum Rule]] ===
{{:Combination Theorem for Sequences/Real/Combined Sum Rule}}
=== [[Combination Theorem for Sequences/Real/Product Rule|Product Rule]] ===
{{:Combination Theorem for Sequences/Real/Product Rule}}
=== [[Combination Theorem for Sequences/Real/Quotient Rule|Quotient Rule]] ===
{{:Combination Theorem for Sequences/Real/Quotient Rule}}

Citation: {"source": "ProofWiki, \"Combination Theorem for Sequences/Real\"", "url": "https://proofwiki.org/wiki/Combination_Theorem_for_Sequences/Real", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1138_0b678ed707 : ∀ (x y : ℕ → ℝ) (l m lam mu : ℝ),
    Filter.Tendsto x Filter.atTop (nhds l) →
    Filter.Tendsto y Filter.atTop (nhds m) →
    (Filter.Tendsto (fun n => x n + y n) Filter.atTop (nhds (l + m)) ∧
      Filter.Tendsto (fun n => x n - y n) Filter.atTop (nhds (l - m)) ∧
      Filter.Tendsto (fun n => lam * x n) Filter.atTop (nhds (lam * l)) ∧
      Filter.Tendsto (fun n => lam * x n + mu * y n) Filter.atTop
        (nhds (lam * l + mu * m)) ∧
      Filter.Tendsto (fun n => x n * y n) Filter.atTop (nhds (l * m)) ∧
      (m ≠ 0 → Filter.Tendsto (fun n => x n / y n) Filter.atTop (nhds (l / m)))) := by
  intro x y l m lam mu hx hy
  exact ⟨hx.add hy, hx.sub hy, tendsto_const_nhds.mul hx,
    (tendsto_const_nhds.mul hx).add (tendsto_const_nhds.mul hy), hx.mul hy,
    fun hm => hx.div hy hm⟩
