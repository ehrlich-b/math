module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Combination Theorem for Sequences/Normed Division Ring\"", "url": "https://proofwiki.org/wiki/Combination_Theorem_for_Sequences/Normed_Division_Ring"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-0otbr9dh.lean"], "exit": 0}, "proof_sha256": "8292c3d7c039af48096f4cfb6e793db8db4a4d88cd3e3aff6cb5d70839429312", "stored_at": "2026-11-24T14:00:31+00:00"}
-/

public section

/--
Let $\struct {R, \norm {\, \cdot \,} }$ be a [[Definition:Normed Division Ring|normed division ring]].
Let $\sequence {x_n}$,  $\sequence {y_n} $ be [[Definition:Sequence|sequences in $R$]].
Let $\sequence {x_n}$ and $\sequence {y_n}$ be [[Definition:Convergent Sequence in Normed Division Ring|convergent in the norm]] $\norm {\, \cdot \,}$ to the following [[Definition:Limit of Sequence (Normed Division Ring)|limits]]:
:$\displaystyle \lim_{n \mathop \to \infty} x_n = l$
:$\displaystyle \lim_{n \mathop \to \infty} y_n = m$
Let $\lambda, \mu \in R$.
Then the following results hold:
=== [[Combination Theorem for Sequences/Normed Division Ring/Sum Rule|Sum Rule]] ===
{{:Combination Theorem for Sequences/Normed Division Ring/Sum Rule}}
=== [[Combination Theorem for Sequences/Normed Division Ring/Difference Rule|Difference Rule]] ===
{{:Combination Theorem for Sequences/Normed Division Ring/Difference Rule}}
=== [[Combination Theorem for Sequences/Normed Division Ring/Multiple Rule|Multiple Rule]] ===
{{:Combination Theorem for Sequences/Normed Division Ring/Multiple Rule}}
=== [[Combination Theorem for Sequences/Normed Division Ring/Combined Sum Rule|Combined Sum Rule]] ===
{{:Combination Theorem for Sequences/Normed Division Ring/Combined Sum Rule}}
=== [[Combination Theorem for Sequences/Normed Division Ring/Product Rule|Product Rule]] ===
{{:Combination Theorem for Sequences/Normed Division Ring/Product Rule}}
=== [[Combination Theorem for Sequences/Normed Division Ring/Inverse Rule|Inverse Rule]] ===
{{:Combination Theorem for Sequences/Normed Division Ring/Inverse Rule}}
=== [[Combination Theorem for Sequences/Normed Division Ring/Quotient Rule|Quotient Rule]] ===
{{:Combination Theorem for Sequences/Normed Division Ring/Quotient Rule}}

Citation: {"source": "ProofWiki, \"Combination Theorem for Sequences/Normed Division Ring\"", "url": "https://proofwiki.org/wiki/Combination_Theorem_for_Sequences/Normed_Division_Ring", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16211_180663864b : ∀ {R : Type*} [NormedDivisionRing R] (x y : ℕ → R) (l m a b : R),
    Filter.Tendsto x Filter.atTop (nhds l) → Filter.Tendsto y Filter.atTop (nhds m) →
      Filter.Tendsto (fun n => x n + y n) Filter.atTop (nhds (l + m)) ∧
      Filter.Tendsto (fun n => x n - y n) Filter.atTop (nhds (l - m)) ∧
      Filter.Tendsto (fun n => a * x n) Filter.atTop (nhds (a * l)) ∧
      Filter.Tendsto (fun n => a * x n + b * y n) Filter.atTop (nhds (a * l + b * m)) ∧
      Filter.Tendsto (fun n => x n * y n) Filter.atTop (nhds (l * m)) ∧
      (l ≠ 0 → Filter.Tendsto (fun n => (x n)⁻¹) Filter.atTop (nhds (l⁻¹))) ∧
      (m ≠ 0 → Filter.Tendsto (fun n => x n / y n) Filter.atTop (nhds (l / m))) := by
  intro R _ x y l m a b hx hy
  refine ⟨hx.add hy, hx.sub hy, Filter.Tendsto.const_mul a hx,
    (Filter.Tendsto.const_mul a hx).add (Filter.Tendsto.const_mul b hy),
    hx.mul hy, ?_, ?_⟩
  · intro hl
    exact hx.inv₀ hl
  · intro hm
    simpa only [div_eq_mul_inv] using hx.mul (hy.inv₀ hm)
