module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Half-Open Real Interval is not Open Set\"", "url": "https://proofwiki.org/wiki/Half-Open_Real_Interval_is_not_Open_Set"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7tjh16ve.lean"], "exit": 0}, "proof_sha256": "d267fe3b8397237a878c2526d6cb095d1dcce3c0d1ee9f04371b61f5aad43b5f", "stored_at": "2026-11-24T14:00:33+00:00"}
-/

public section

/--
Let $\R$ be the [[Definition:Real Number Line|real number line]] considered as an [[Definition:Euclidean Space|Euclidean space]].
Let $\hointr a b \subset \R$ be a [[Definition:Half-Open Real Interval|half-open interval]] of $\R$.
Then $\hointr a b$ is not an [[Definition:Open Set (Metric Space)|open set]] of $\R$.
Similarly, the [[Definition:Half-Open Real Interval|half-open interval]] $\hointl a b \subset \R$ is not an [[Definition:Open Set (Metric Space)|open set]] of $\R$.

Citation: {"source": "ProofWiki, \"Half-Open Real Interval is not Open Set\"", "url": "https://proofwiki.org/wiki/Half-Open_Real_Interval_is_not_Open_Set", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6003_682bd563fa : ∀ a b : ℝ, a < b → ¬ IsOpen (Set.Ico a b) ∧ ¬ IsOpen (Set.Ioc a b) := by
  intro a b hab
  constructor
  · intro hopen
    have ha : a ∈ Set.Ico a b := ⟨le_rfl, hab⟩
    obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp hopen) a ha
    have hmem : a - ε / 2 ∈ Metric.ball a ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos]
      · linarith
      · linarith
    have hcontra : a - ε / 2 ∈ Set.Ico a b := hball hmem
    linarith [hcontra.1]
  · intro hopen
    have hb : b ∈ Set.Ioc a b := ⟨hab, le_rfl⟩
    obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp hopen) b hb
    have hmem : b + ε / 2 ∈ Metric.ball b ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos]
      · linarith
      · linarith
    have hcontra : b + ε / 2 ∈ Set.Ioc a b := hball hmem
    linarith [hcontra.2]
