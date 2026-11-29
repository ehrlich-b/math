module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Boundary is Intersection of Closure with Closure of Complement\"", "url": "https://proofwiki.org/wiki/Boundary_is_Intersection_of_Closure_with_Closure_of_Complement"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-cmez5551.lean"], "exit": 0}, "proof_sha256": "bf1184711d05b006b4347d34dd539d4b8a68cf3707ac2a2c4e13aa7a70fbc8ca", "stored_at": "2026-11-24T14:00:33+00:00"}
-/

public section

/--
Let $T$ be a [[Definition:Topological Space|topological space]].
Let $X \subseteq T$.
Let $\partial X$ denote the [[Definition:Boundary (Topology)|boundary]] of $X$, defined as:
:$\partial X = X^- \setminus X^\circ$
Let $\overline X = T \setminus X$ denote the [[Definition:Relative Complement|complement]] of $X$ in $T$.
Let $X^-$ denote the [[Definition:Closure (Topology)|closure]] of $X$.
Then:
:$\partial X = X^- \cap \paren {\overline X}^-$

Citation: {"source": "ProofWiki, \"Boundary is Intersection of Closure with Closure of Complement\"", "url": "https://proofwiki.org/wiki/Boundary_is_Intersection_of_Closure_with_Closure_of_Complement", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2737_72db271cfb : ∀ {T : Type*} [TopologicalSpace T] (X : Set T), closure X \ interior X = closure X ∩ closure (Xᶜ) := by
  intro T _ X
  rw [closure_compl]
  rfl
