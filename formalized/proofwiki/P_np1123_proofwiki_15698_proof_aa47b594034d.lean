module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Riemann Zeta Function of 8\"", "url": "https://proofwiki.org/wiki/Riemann_Zeta_Function_of_8"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7r_pd2or.lean"], "exit": 0}, "proof_sha256": "aa47b594034d20459d8b6fbfa0ce24e1a1eafa447cf17a92e41010f68ae34055", "stored_at": "2026-11-24T15:00:59+00:00"}
-/

public section

/--
The [[Definition:Riemann Zeta Function|Riemann zeta function]] of $8$ is given by:
{{begin-eqn}}
{{eqn | l = \map \zeta 8
      | r = \dfrac 1 {1^8} +  \dfrac 1 {2^8} +  \dfrac 1 {3^8} +  \dfrac 1 {4^8} + \cdots
      | c =
}}
{{eqn | r = \dfrac {\pi^8} {9450}
      | c =
}}
{{eqn | o = \approx
      | r = 1 \cdotp 00408 \, 3 \ldots
      | c =
}}
{{end-eqn}}

Citation: {"source": "ProofWiki, \"Riemann Zeta Function of 8\"", "url": "https://proofwiki.org/wiki/Riemann_Zeta_Function_of_8", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15698_50a311c9b1 : riemannZeta 8 = (Real.pi : ℂ) ^ 8 / 9450 := by
  have h7 : bernoulli' 7 = 0 :=
    bernoulli'_eq_zero_of_odd (by norm_num) (by norm_num)
  have hc2 : Nat.choose 8 2 = 28 := by decide
  have hc4 : Nat.choose 8 4 = 70 := by decide
  have hc6 : Nat.choose 8 6 = 28 := by decide
  have hB : bernoulli 8 = -(1 : ℚ) / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num)]
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, bernoulli'_five, bernoulli'_six, h7,
      hc2, hc4, hc6]
  convert riemannZeta_two_mul_nat (k := 4) (by norm_num) using 1
  all_goals norm_num [hB]
  ring
