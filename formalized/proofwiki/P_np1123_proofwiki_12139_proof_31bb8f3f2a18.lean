module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Meet is Increasing\"", "url": "https://proofwiki.org/wiki/Meet_is_Increasing"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-8lrth55w.lean"], "exit": 0}, "proof_sha256": "31bb8f3f2a18a8d5bc3354659706c052a05ee36c3967d5861edc1a4051a652fc", "stored_at": "2026-11-24T13:00:25+00:00"}
-/

public section

/--
Let $\left({S, \preceq}\right)$ be a [[Definition:Meet Semilattice|meet semilattice]].
Let $f: S \times S \to S$ be a [[Definition:Mapping|mapping]] such that
:$\forall s, t \in S: f\left({s, t}\right) = s \wedge t$
Then:
:$f$ is [[Definition:Increasing Mapping|increasing]] as a [[Definition:Mapping|mapping]] from [[Definition:Cartesian Product of Ordered Sets|Cartesian product]] $\left({S\times S, \precsim}\right)$ of $\left({S, \preceq}\right)$ and $\left({S, \preceq}\right)$ into $\left({S, \preceq}\right)$.

Citation: {"source": "ProofWiki, \"Meet is Increasing\"", "url": "https://proofwiki.org/wiki/Meet_is_Increasing", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12139_66fb8ecda0 : ∀ {S : Type*} [SemilatticeInf S] (f : S × S → S),
  (∀ s t, f (s, t) = s ⊓ t) → Monotone f := by
  intro S _ f hf ⟨a, b⟩ ⟨c, d⟩ hxy
  change a ≤ c ∧ b ≤ d at hxy
  simpa only [hf] using inf_le_inf hxy.1 hxy.2
