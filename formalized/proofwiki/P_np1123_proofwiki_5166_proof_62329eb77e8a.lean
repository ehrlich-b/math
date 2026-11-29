module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Gamma Function is Smooth on Positive Reals\"", "url": "https://proofwiki.org/wiki/Gamma_Function_is_Smooth_on_Positive_Reals"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-n2e1rpu8.lean"], "exit": 0}, "proof_sha256": "62329eb77e8a390c7d7f2386f93809e2a83a5173c3e7322e9aff50130ef30531", "stored_at": "2026-11-24T16:01:05+00:00"}
-/

public section

/--
Let $\Gamma: \R_{>0} \to \R$ be the [[Definition:Gamma Function|Gamma function]], [[Definition:Restriction of Mapping|restricted]] to the [[Definition:Strictly Positive Real Number|strictly positive real numbers]].
Then $\Gamma$ is [[Definition:Smooth Function|smooth]].
{{expand|I'm quite sure it's analytic on all of its domain}}

Citation: {"source": "ProofWiki, \"Gamma Function is Smooth on Positive Reals\"", "url": "https://proofwiki.org/wiki/Gamma_Function_is_Smooth_on_Positive_Reals", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5166_8fc03dadbf : ContDiffOn ℝ ⊤ Real.Gamma (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z (fun m hm => ?_)).differentiableWithinAt
    have hz' : z.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
    have hzpos : (0 : ℝ) < z.re := hz
    rw [hz'] at hzpos
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) hzpos
  have hopen : IsOpen {z : ℂ | 0 < z.re} := by
    simpa using (isOpen_lt continuous_const Complex.continuous_re)
  have hcd : ContDiffOn ℂ ⊤ Complex.Gamma {z : ℂ | 0 < z.re} :=
    hdiff.contDiffOn hopen
  intro x hx
  have hxC : (x : ℂ) ∈ {z : ℂ | 0 < z.re} := by simpa using hx
  have hc : ContDiffAt ℂ ⊤ Complex.Gamma (x : ℂ) :=
    hcd.contDiffAt (hopen.mem_nhds hxC)
  have ho : ContDiffAt ℝ ⊤ (Complex.ofRealCLM : ℝ → ℂ) x :=
    Complex.ofRealCLM.contDiff.contDiffAt
  have hcR : ContDiffAt ℝ ⊤ Complex.Gamma (x : ℂ) := hc.restrict_scalars (𝕜 := ℝ)
  have hcomp : ContDiffAt ℝ ⊤ (fun y : ℝ => Complex.Gamma (Complex.ofRealCLM y)) x :=
    hcR.comp x ho
  have hreal : ContDiffAt ℝ ⊤
      (fun y : ℝ => Complex.reCLM (Complex.Gamma (Complex.ofRealCLM y))) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x hcomp
  have hg : ContDiffAt ℝ ⊤ Real.Gamma x := by
    simpa only [Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.Gamma_ofReal,
      Complex.ofReal_re] using hreal
  exact hg.contDiffWithinAt
