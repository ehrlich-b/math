module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Nested Sphere Theorem\"", "url": "https://proofwiki.org/wiki/Nested_Sphere_Theorem"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-9wtfjb06.lean"], "exit": 0}, "proof_sha256": "2e0027234108f06bdbf474deaccf930be64a56ee98a3d8659669386175f0bb57", "stored_at": "2026-11-24T16:01:07+00:00"}
-/

public section

/--
Let $M = \left({A, d}\right)$ be a [[Definition:Complete Metric Space|complete metric space]].
Let $\left\langle{S_n}\right\rangle$ be a [[Definition:Sequence|sequence]] of [[Definition:Closed Ball|closed balls]] in $M$ defined by:
: $S_n = B^-_{\rho_n} \left({x_n}\right)$
where $\rho_n \to 0$ as $n \to \infty$ and:
: $S_1 \supseteq S_2 \supseteq \cdots \supseteq S_n \supseteq \cdots$
Then there exists $x \in A$ such that:
:$\displaystyle \bigcap_{n \mathop = 1}^\infty S_n = \left\{{x}\right\}$

Citation: {"source": "ProofWiki, \"Nested Sphere Theorem\"", "url": "https://proofwiki.org/wiki/Nested_Sphere_Theorem", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6856_ab9323e460 : ∀ (α : Type*) [MetricSpace α] [CompleteSpace α]
    (x : ℕ → α) (ρ : ℕ → ℝ),
    (∀ n, 0 ≤ ρ (n + 1)) →
    Filter.Tendsto ρ Filter.atTop (nhds 0) →
    (∀ n, Metric.closedBall (x (n + 2)) (ρ (n + 2)) ⊆
      Metric.closedBall (x (n + 1)) (ρ (n + 1))) →
    ∃ a : α, (⋂ n : ℕ, Metric.closedBall (x (n + 1)) (ρ (n + 1))) = {a} := by
  intro α hmetric hcomplete x ρ hnonneg hlim hnest
  let B : ℕ → Set α := fun n => Metric.closedBall (x (n + 1)) (ρ (n + 1))
  let y : ℕ → α := fun n => x (n + 1)
  have hstep : ∀ n, B (n + 1) ⊆ B n := by
    intro n
    simpa [B] using hnest n
  have hanti : Antitone B := antitone_nat_of_succ_le hstep
  have hcenter : ∀ n m, n ≤ m → y m ∈ B n := by
    intro n m hnm
    apply hanti hnm
    simp [B, y, hnonneg m]
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ n, ρ (n + 1) < ε := by
    intro ε hε
    have hev : ∀ᶠ k : ℕ in Filter.atTop, ρ k < ε :=
      hlim.eventually (Iio_mem_nhds hε)
    obtain ⟨N, hN⟩ := (Filter.eventually_atTop.1 hev)
    exact ⟨N, hN (N + 1) (by omega)⟩
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hsmall (ε / 2) (by linarith)
    refine ⟨N, ?_⟩
    intro m hm k hk
    have hmB := hcenter N m hm
    have hkB := hcenter N k hk
    have hmD : dist (y m) (y N) ≤ ρ (N + 1) := by
      simpa [B, y, Metric.mem_closedBall] using hmB
    have hkD : dist (y N) (y k) ≤ ρ (N + 1) := by
      simpa [dist_comm] using (show dist (y k) (y N) ≤ ρ (N + 1) by
        simpa [B, y, Metric.mem_closedBall] using hkB)
    calc
      dist (y m) (y k) ≤ dist (y m) (y N) + dist (y N) (y k) := dist_triangle _ _ _
      _ ≤ ρ (N + 1) + ρ (N + 1) := add_le_add hmD hkD
      _ < ε := by linarith
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  have haB : ∀ n, a ∈ B n := by
    intro n
    apply Metric.isClosed_closedBall.mem_of_tendsto ha
    filter_upwards [Filter.eventually_atTop.2 ⟨n, fun m hm => hcenter n m hm⟩] with m hm
    exact hm
  have haI : a ∈ ⋂ n : ℕ, B n := Set.mem_iInter.mpr haB
  refine ⟨a, ?_⟩
  ext z
  constructor
  · intro hz
    have hzB : ∀ n, z ∈ B n := Set.mem_iInter.mp hz
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨n, hn⟩ := hsmall (ε / 2) (by linarith)
    have hzD : dist z (y n) ≤ ρ (n + 1) := by
      simpa [B, y, Metric.mem_closedBall] using hzB n
    have haD : dist (y n) a ≤ ρ (n + 1) := by
      simpa [dist_comm] using (show dist a (y n) ≤ ρ (n + 1) by
        simpa [B, y, Metric.mem_closedBall] using haB n)
    calc
      dist z a ≤ dist z (y n) + dist (y n) a := dist_triangle _ _ _
      _ ≤ ρ (n + 1) + ρ (n + 1) := add_le_add hzD haD
      _ ≤ ε := by linarith
  · intro hz
    rw [hz]
    exact haI
