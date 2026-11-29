module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Satisfiable Set Union Tautology is Satisfiable\"", "url": "https://proofwiki.org/wiki/Satisfiable_Set_Union_Tautology_is_Satisfiable"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-voryod10.lean"], "exit": 0}, "proof_sha256": "5c2d82107f97aaca8f08c0115b53415ad227acb1dec2b807c8ed134f867c70e3", "stored_at": "2026-11-24T14:00:28+00:00"}
-/

public section

/--
Let $\mathcal L$ be a [[Definition:Logical Language|logical language]].
Let $\mathscr M$ be a [[Definition:Formal Semantics|formal semantics]] for $\mathcal L$.
Let $\mathcal F$ be an [[Definition:Satisfiable Set of Formulas|$\mathscr M$-satisfiable set of formulas]] from $\mathcal L$.
Let $\phi$ be a [[Definition:Tautology (Formal Semantics)|tautology]] for $\mathscr M$.
Then $\mathcal F \cup \left\{{\phi}\right\}$ is also [[Definition:Satisfiable Set of Formulas|$\mathscr M$-satisfiable]].

Citation: {"source": "ProofWiki, \"Satisfiable Set Union Tautology is Satisfiable\"", "url": "https://proofwiki.org/wiki/Satisfiable_Set_Union_Tautology_is_Satisfiable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8865_be1db238ab : ∀ (L : Type) (M : Type) (Sat : M → L → Prop) (F : Set L) (φ : L),
    (∃ m : M, ∀ ψ ∈ F, Sat m ψ) →
    (∀ m : M, Sat m φ) →
    ∃ m : M, ∀ ψ ∈ F ∪ {φ}, Sat m ψ := by
  rintro L M Sat F φ ⟨m, hm⟩ hφ
  refine ⟨m, fun ψ hψ => ?_⟩
  change ψ ∈ F ∨ ψ ∈ ({φ} : Set L) at hψ
  rcases hψ with hF | hφ'
  · exact hm ψ hF
  · have : ψ = φ := Set.mem_singleton_iff.mp hφ'
    subst ψ
    exact hφ m
