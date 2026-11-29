module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Terminal Object as Limit\"", "url": "https://proofwiki.org/wiki/Terminal_Object_as_Limit"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-2ufsyzed.lean"], "exit": 0}, "proof_sha256": "3d1eaae0413de8a703962cfa1490a2f8c145112b66f7e4826baac02268485739", "stored_at": "2026-11-24T16:01:14+00:00"}
-/

public section

/--
Let $\mathbf C$ be a [[Definition:Metacategory|metacategory]].
Let $\mathbf C$ have a [[Definition:Terminal Object|terminal object]] $1$.
Then $1$ is the [[Definition:Limit (Category Theory)|limit]] of the [[Definition:Unique|unique]] [[Definition:Diagram (Category Theory)|diagram]] $D: \mathbf 0 \to \mathbf C$, where $\mathbf 0$ is the [[Definition:Zero (Category)|zero category]].

Citation: {"source": "ProofWiki, \"Terminal Object as Limit\"", "url": "https://proofwiki.org/wiki/Terminal_Object_as_Limit", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_6104_2bf36c91f1 : ∀ {C : Type u} [CategoryTheory.Category C] (T : C), CategoryTheory.Limits.IsTerminal T → ∀ (D : CategoryTheory.Functor (CategoryTheory.Discrete PEmpty) C), ∃ c : CategoryTheory.Limits.Cone D, c.pt = T ∧ Nonempty (CategoryTheory.Limits.IsLimit c) := by
  intro C _ T hT D
  let c : CategoryTheory.Limits.Cone D :=
    ⟨T, { app := fun j => PEmpty.elim j.as
          naturality := by intro i j f; exact PEmpty.elim i.as }⟩
  refine ⟨c, rfl, ⟨{
    lift := fun s => hT.lift (CategoryTheory.Limits.asEmptyCone s.pt)
    fac := by intro s j; exact PEmpty.elim j.as
    uniq := by intros; exact hT.hom_ext _ _
  }⟩⟩
