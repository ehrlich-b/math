module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Poisson Brackets of Harmonic Oscillator\"", "url": "https://proofwiki.org/wiki/Poisson_Brackets_of_Harmonic_Oscillator"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ttb3b2xq.lean"], "exit": 0}, "proof_sha256": "39fdd5b3b7cbe45247c0445f2bf53df77b541ff3aee3a5be6b7cc41ff6aa9408", "stored_at": "2026-11-24T14:00:32+00:00"}
-/

public section

/--
Let $P$ be a [[Definition:Kinetic Energy of Classical Particle|classical]] [[Definition:Harmonic Oscillator|harmonic oscillator]].
Let the [[Definition:Real-Valued Function|real-valued function]] $\map x t$ be the [[Definition:Position|position]] of $P$, where $t$ is [[Definition:Time|time]].
Then $P$ has the following [[Definition:Poisson Bracket|Poisson brackets]]:
:$\sqbrk {x, p} = 1$
:$\sqbrk {x, H} = \dfrac p m$
:$\sqbrk {p, H} = - k x$

Citation: {"source": "ProofWiki, \"Poisson Brackets of Harmonic Oscillator\"", "url": "https://proofwiki.org/wiki/Poisson_Brackets_of_Harmonic_Oscillator", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18101_c2a5159863 : ∀ (m k q r : ℝ), 0 < m → 0 < k →
    let H : ℝ → ℝ → ℝ := fun q' r' => r' ^ 2 / (2 * m) + k * q' ^ 2 / 2
    let dx : ℝ × ℝ := (1, 0)
    let dp : ℝ × ℝ := (0, 1)
    let dH : ℝ × ℝ := (deriv (fun q' => H q' r) q, deriv (fun r' => H q r') r)
    let poissonBracket : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun f g =>
      f.1 * g.2 - f.2 * g.1
    poissonBracket dx dp = 1 ∧
      poissonBracket dx dH = r / m ∧
      poissonBracket dp dH = -k * q := by
  intro m k q r hm hk
  dsimp
  simp [deriv_const]
  constructor <;> ring
