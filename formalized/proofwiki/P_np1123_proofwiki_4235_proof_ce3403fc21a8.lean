module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Limit of Sequence is Limit of Real Function\"", "url": "https://proofwiki.org/wiki/Limit_of_Sequence_is_Limit_of_Real_Function"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-24v5pg2d.lean"], "exit": 0}, "proof_sha256": "ce3403fc21a8c6440422870b6ad3eef6586807c7bfbda0ac96a60e162f41aca1", "stored_at": "2026-11-24T15:01:07+00:00"}
-/

public section

/--
Let $\sequence {a_n}$ be a [[Definition:Real Sequence|real sequence]].
Let $f: x \mapsto \map f x$ be a [[Definition:Real Function|real function]].
Suppose the [[Definition:Limit at Infinity|limit]]:
:$\displaystyle \lim_{x \mathop \to +\infty} \map f x$
exists.
If for every $n$ in the [[Definition:Domain of Mapping|domain]] of $\sequence {a_n}$:
:$\map f n = a_n$
then:
:$\displaystyle \lim_{n \mathop \to +\infty} \ a_n = \displaystyle \lim_{x \mathop \to +\infty} \map f x$

Citation: {"source": "ProofWiki, \"Limit of Sequence is Limit of Real Function\"", "url": "https://proofwiki.org/wiki/Limit_of_Sequence_is_Limit_of_Real_Function", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4235_aa339e5737 : ∀ (a : ℕ → ℝ) (f : ℝ → ℝ), (∃ l : ℝ, Filter.Tendsto f Filter.atTop (nhds l)) → (∀ n : ℕ, f (n : ℝ) = a n) → ∃ l : ℝ, Filter.Tendsto a Filter.atTop (nhds l) ∧ Filter.Tendsto f Filter.atTop (nhds l) := by
  intro a f hlim hseq
  rcases hlim with ⟨l, hl⟩
  refine ⟨l, ?_, hl⟩
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hcomp : Filter.Tendsto (fun n : ℕ => f (n : ℝ)) Filter.atTop (nhds l) :=
    hl.comp hcast
  convert hcomp using 1
  funext n
  exact (hseq n).symm
