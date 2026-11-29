module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Uniform Limit of Analytic Functions is Analytic\"", "url": "https://proofwiki.org/wiki/Uniform_Limit_of_Analytic_Functions_is_Analytic"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-007zp2x8.lean"], "exit": 0}, "proof_sha256": "1b37f24e0b05b12539bacdd9cedb139630bcdd8eef165d476415194b9770d732", "stored_at": "2026-11-24T15:01:03+00:00"}
-/

public section

/--
Let $U$ be an [[Definition:Open Set (Complex Analysis)|open subset]] of $\C$.
Let $\left\{ {f_n}\right\}_{n \mathop \in \N}$ be a [[Definition:Sequence|sequence]] of [[Definition:Analytic Function|analytic functions]] $f_n : U \to \C$.
Let $\left\{ {f_n}\right\}$ [[Definition:Locally Uniform Convergence|converge locally uniformly]] to $f$ on $U$.
Then $f$ is [[Definition:Analytic Function|analytic]].

Citation: {"source": "ProofWiki, \"Uniform Limit of Analytic Functions is Analytic\"", "url": "https://proofwiki.org/wiki/Uniform_Limit_of_Analytic_Functions_is_Analytic", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2680_90deee0e77 : ∀ (U : Set ℂ), IsOpen U → ∀ (f : ℕ → ℂ → ℂ), (∀ n, AnalyticOn ℂ (f n) U) → ∀ (g : ℂ → ℂ), TendstoLocallyUniformlyOn f g Filter.atTop U → AnalyticOn ℂ g U := by
  intro U hU f hf g hconv
  exact (Complex.analyticOn_iff_differentiableOn hU).2
    (hconv.differentiableOn (Filter.Eventually.of_forall fun n =>
      (Complex.analyticOn_iff_differentiableOn hU).mp (hf n)) hU)
