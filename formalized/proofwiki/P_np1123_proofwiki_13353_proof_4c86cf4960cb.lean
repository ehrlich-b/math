module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Limit of x to the x\"", "url": "https://proofwiki.org/wiki/Limit_of_x_to_the_x"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-e14b2uvw.lean"], "exit": 0}, "proof_sha256": "4c86cf4960cbbaf2c434a2638024abced91cde419c20cfda8a34eab235acabd0", "stored_at": "2026-11-24T13:00:37+00:00"}
-/

public section

/--
Let $f: \R \to \R$ be defined on $\left [{0 \,.\,.\, \to} \right)$ with $f \left({x}\right) = x^x$.
Then:
:$\displaystyle \lim_{x \to 0^+} x^x = 1$
Equivalently, from the definition of [[Definition:Power (Algebra)/Real Number|power]]:
:$\displaystyle \lim_{x \to 0^+} \exp \left({x \ln x}\right) = 1$

Citation: {"source": "ProofWiki, \"Limit of x to the x\"", "url": "https://proofwiki.org/wiki/Limit_of_x_to_the_x", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13353_69ae025b2e : Filter.Tendsto (fun x : ℝ => x ^ x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hlog : Filter.Tendsto (fun x : ℝ => x * Real.log x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.rpow_one, mul_comm] using
      (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one)
  have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (x * Real.log x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    convert (Real.continuous_exp.tendsto 0).comp hlog using 1
    · funext x
      rfl
    · rw [Real.exp_zero]
  refine hexp.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  rw [Real.rpow_def_of_pos hx, mul_comm]
