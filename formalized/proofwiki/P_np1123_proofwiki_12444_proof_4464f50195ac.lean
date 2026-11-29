module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Sum of Elements in Inverse of Combinatorial Matrix\"", "url": "https://proofwiki.org/wiki/Sum_of_Elements_in_Inverse_of_Combinatorial_Matrix"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ie8w_1_8.lean"], "exit": 0}, "proof_sha256": "4464f50195ac870a53729f1edf4006aef469f431cb6d008aa2806c461b02d07a", "stored_at": "2026-11-24T14:00:30+00:00"}
-/

public section

/--
Let $C_n$ be the [[Definition:Combinatorial Matrix|combinatorial matrix]] of [[Definition:Order of Square Matrix|order $n$]] given by:
:$C_n = \begin{bmatrix}
x + y & y & \cdots & y \\
y & x + y & \cdots & y \\
\vdots & \vdots & \ddots & \vdots \\
y & y & \cdots & x + y
\end{bmatrix}$
Let $C_n^{-1}$ be its [[Definition:Inverse Matrix|inverse]], from [[Inverse of Combinatorial Matrix]]:
:$b_{i j} = \dfrac {-y + \delta_{i j} \left({x + n y}\right)} {x \left({x + n y}\right)}$
where $\delta_{i j}$ is the [[Definition:Kronecker Delta|Kronecker delta]].
The sum of all the [[Definition:Element of Matrix|elements]] of $C_n^{-1}$ is:
:$\displaystyle \sum_{1 \mathop \le i, \ j \mathop \le n} b_{i j} = \dfrac n {x + n y}$

Citation: {"source": "ProofWiki, \"Sum of Elements in Inverse of Combinatorial Matrix\"", "url": "https://proofwiki.org/wiki/Sum_of_Elements_in_Inverse_of_Combinatorial_Matrix", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12444_d1631998cb : ∀ (n : ℕ) (x y : ℝ), x ≠ 0 → x + (n : ℝ) * y ≠ 0 →
  (∑ i : Fin n, ∑ j : Fin n,
    (-y + (if i = j then x + (n : ℝ) * y else 0)) /
      (x * (x + (n : ℝ) * y))) =
    (n : ℝ) / (x + (n : ℝ) * y) := by
  intro n x y hx hxy
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n,
        (-y + (if i = j then x + (n : ℝ) * y else 0))) = (n : ℝ) * x := by
    simp [Finset.sum_add_distrib]
  calc
    (∑ i : Fin n, ∑ j : Fin n,
        (-y + (if i = j then x + (n : ℝ) * y else 0)) /
          (x * (x + (n : ℝ) * y))) =
        (∑ i : Fin n, ∑ j : Fin n,
          (-y + (if i = j then x + (n : ℝ) * y else 0))) /
          (x * (x + (n : ℝ) * y)) := by
      have hdiv (g : Fin n → ℝ) :
          (∑ j : Fin n, g j / (x * (x + (n : ℝ) * y))) =
            (∑ j : Fin n, g j) / (x * (x + (n : ℝ) * y)) := by
        simpa using (Finset.sum_div Finset.univ g (x * (x + (n : ℝ) * y))).symm
      simp_rw [hdiv]
    _ = ((n : ℝ) * x) / (x * (x + (n : ℝ) * y)) := by rw [hsum]
    _ = (n : ℝ) / (x + (n : ℝ) * y) := by
      field_simp [hx, hxy]
