module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Oscillation at Point (Infimum) equals Oscillation at Point (Epsilon-Neighborhood)\"", "url": "https://proofwiki.org/wiki/Oscillation_at_Point_(Infimum)_equals_Oscillation_at_Point_(Epsilon-Neighborhood)"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-znp58uny.lean"], "exit": 0}, "proof_sha256": "b361b372df937a4e80293227f967ee5d80f81fa83fa502a63e0783ad169f3bc1", "stored_at": "2026-11-24T15:01:17+00:00"}
-/

public section

/--
Let $f: D \to \R$ be a [[Definition:Real Function|real function]] where $D \subseteq \R$.
Let $x$ be a [[Definition:Element|point]] in $D$.
Let $N_x$ be the [[Definition:Set|set]] of [[Definition:Neighborhood (Real Analysis)/Open Subset|open subset neighborhoods]] of $x$.
Let $E_x$ be the [[Definition:Set|set]] of [[Definition:Epsilon-Neighborhood (Real Number Line)|$\epsilon$-neighborhoods]] of $x$.
Let $\map {\omega_f} x$ be the [[Definition:Oscillation/Real Space/Oscillation at Point/Infimum|oscillation]] of $f$ at $x$ based on $N_x$:
:$\map {\omega_f} x = \inf \set {\map {\omega_f} I: I \in N_x}$
where $\map {\omega_f} I$ is the [[Definition:Oscillation/Real Space/Oscillation on Set|oscillation]] of $f$ on $I$:
:$\map {\omega_f} I = \sup \set {\size {\map f y - \map f z}: y, z \in I \cap D}$
Let $\map {\omega^E_f} x$ be the [[Definition:Oscillation/Real Space/Oscillation at Point/Infimum|oscillation]] of $f$ at $x$ based on $E_x$:
:$\map {\omega^E_f} x = \inf \set {\map {\omega_f} I: I \in E_x}$
Then:
:$\map {\omega_f} x \in \R$ {{iff}} $\map {\omega^E_f} x \in \R$
and, if $\map {\omega_f} x$ and $\map {\omega^E_f} x$ exist as [[Definition:Real Number|real numbers]]:
:$\map {\omega_f} x = \map {\omega^E_f} x$

Citation: {"source": "ProofWiki, \"Oscillation at Point (Infimum) equals Oscillation at Point (Epsilon-Neighborhood)\"", "url": "https://proofwiki.org/wiki/Oscillation_at_Point_(Infimum)_equals_Oscillation_at_Point_(Epsilon-Neighborhood)", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12927_90e1e31139 : ∀ (D : Set ℝ) (f : D → ℝ) (x : D),
      let oscOn : Set ℝ → ENNReal := fun I =>
        sSup {r : ENNReal | ∃ y z : D, (y : ℝ) ∈ I ∧ (z : ℝ) ∈ I ∧
          r = ENNReal.ofReal |f y - f z|}
      let oscOpen : ENNReal :=
        sInf {w : ENNReal | ∃ I : Set ℝ, IsOpen I ∧ (x : ℝ) ∈ I ∧ w = oscOn I}
      let oscEps : ENNReal :=
        sInf {w : ENNReal | ∃ ε : ℝ, 0 < ε ∧
          w = oscOn (Metric.ball (x : ℝ) ε)}
      (oscOpen ≠ ⊤ ↔ oscEps ≠ ⊤) ∧
        (oscOpen ≠ ⊤ → oscEps ≠ ⊤ → oscOpen = oscEps) := by
  intro D f x
  let oscOn : Set ℝ → ENNReal := fun I =>
    sSup {r : ENNReal | ∃ y z : D, (y : ℝ) ∈ I ∧ (z : ℝ) ∈ I ∧
      r = ENNReal.ofReal |f y - f z|}
  let oscOpen : ENNReal :=
    sInf {w : ENNReal | ∃ I : Set ℝ, IsOpen I ∧ (x : ℝ) ∈ I ∧ w = oscOn I}
  let oscEps : ENNReal :=
    sInf {w : ENNReal | ∃ ε : ℝ, 0 < ε ∧
      w = oscOn (Metric.ball (x : ℝ) ε)}
  change (oscOpen ≠ ⊤ ↔ oscEps ≠ ⊤) ∧
    (oscOpen ≠ ⊤ → oscEps ≠ ⊤ → oscOpen = oscEps)
  have hmono (I J : Set ℝ) (hIJ : I ⊆ J) : oscOn I ≤ oscOn J := by
    refine sSup_le fun r hr => ?_
    rcases hr with ⟨y, z, hy, hz, rfl⟩
    exact le_sSup ⟨y, z, hIJ hy, hIJ hz, rfl⟩
  have hEq : oscOpen = oscEps := by
    apply le_antisymm
    · apply le_sInf
      intro w hw
      rcases hw with ⟨ε, hε, rfl⟩
      apply sInf_le
      exact ⟨Metric.ball (x : ℝ) ε, Metric.isOpen_ball, by simpa using hε, rfl⟩
    · apply le_sInf
      intro w hw
      rcases hw with ⟨I, hI, hx, rfl⟩
      obtain ⟨ε, hε, hsub⟩ := (Metric.isOpen_iff.mp hI) (x : ℝ) hx
      exact le_trans (sInf_le ⟨ε, hε, rfl⟩) (hmono _ _ hsub)
  constructor
  · rw [hEq]
  · intro _ _
    exact hEq
