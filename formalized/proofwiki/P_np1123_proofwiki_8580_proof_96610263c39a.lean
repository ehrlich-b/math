module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Open Ball in Euclidean Plus Metric is Subset of Equivalent Ball in Euclidean Metric\"", "url": "https://proofwiki.org/wiki/Open_Ball_in_Euclidean_Plus_Metric_is_Subset_of_Equivalent_Ball_in_Euclidean_Metric"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-6ohi04qd.lean"], "exit": 0}, "proof_sha256": "96610263c39aead56d3acd494e88156a04193b802ad19584997fae25a2d2470b", "stored_at": "2026-11-24T16:00:57+00:00"}
-/

public section

/--
Let $\R$ be the [[Definition:Real Number|set of real numbers]].
Let $d: \R \times \R \to \R$ be the [[Definition:Euclidean Plus Metric|Euclidean plus metric]]:
:$\map d {x, y} := \size {x - y} + \displaystyle \sum_{i \mathop = 1}^\infty 2^{-i} \map \inf {1, \size {\max_{j \mathop \le i} \frac 1 {\size {x - r_j} } - \max_{j \mathop \le i} \frac 1 {\size {y - r_j} } } }$
Let $d': \R \times \R \to \R$ be the [[Definition:Euclidean Metric on Real Number Plane|Euclidean metric]].
Let $\epsilon \in \R_{>0}$ be a [[Definition:Strictly Positive Real Number|(strictly) positive real number]].
Let $\map {B_\epsilon} {p; d}$ be an [[Definition:Open Ball of Metric Space|open $\epsilon$-ball]] of $p$ in $\R$ on $d$.
Let $\map {B'_\epsilon} {p; d'}$ be an [[Definition:Open Ball of Metric Space|open $\epsilon$-ball]] of $p$ in $\R$ on $d'$.
Then:
:$\map {B_\epsilon} {p; d} \subseteq \map {B'_\epsilon} {p; d'}$

Citation: {"source": "ProofWiki, \"Open Ball in Euclidean Plus Metric is Subset of Equivalent Ball in Euclidean Metric\"", "url": "https://proofwiki.org/wiki/Open_Ball_in_Euclidean_Plus_Metric_is_Subset_of_Equivalent_Ball_in_Euclidean_Metric", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8580_ae82416436 : ∀ (r : ℕ → ℝ) (p ε : ℝ), 0 < ε → {x : ℝ | |p - x| + (∑' i : ℕ, ((2 : ℝ)⁻¹) ^ (i + 1) * min 1 (abs ((Finset.Icc 1 (i + 1)).sup' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le i)⟩⟩) (fun j => 1 / |p - r j|) - (Finset.Icc 1 (i + 1)).sup' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le i)⟩⟩) (fun j => 1 / |x - r j|)))) < ε} ⊆ {x : ℝ | |p - x| < ε} := by
  intro r p ε hε x hx
  let f : ℕ → ℝ := fun i => ((2 : ℝ)⁻¹) ^ (i + 1) * min 1 (abs ((Finset.Icc 1 (i + 1)).sup' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le i)⟩⟩) (fun j => 1 / |p - r j|) - (Finset.Icc 1 (i + 1)).sup' (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le i)⟩⟩) (fun j => 1 / |x - r j|)))
  change |p - x| + (∑' i : ℕ, f i) < ε at hx
  have hsum : 0 ≤ ∑' i : ℕ, f i := by
    apply tsum_nonneg
    intro i
    dsimp [f]
    positivity
  change |p - x| < ε
  linarith
