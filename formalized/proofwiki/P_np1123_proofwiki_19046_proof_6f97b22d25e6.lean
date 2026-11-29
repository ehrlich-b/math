module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Basis Test for Adherent Point\"", "url": "https://proofwiki.org/wiki/Basis_Test_for_Adherent_Point"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-qev6330k.lean"], "exit": 0}, "proof_sha256": "6f97b22d25e67ab0d94e54ad3db5d4b2862d9149b4881e93cd90278c3b7d69aa", "stored_at": "2026-11-24T12:00:43+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau}$ be a [[Definition:Topological Space|topological space]].
Let $\BB$ be a [[Definition:Synthetic Basis|synthetic basis]] of $T$.
Let $H \subseteq S$.
Then $x \in S$ is an [[Definition:Adherent Point|adherent point]] of $H$ {{iff}}:
:$\forall U \in \BB : x \in U$ satisfies $H \cap U \ne \O$

Citation: {"source": "ProofWiki, \"Basis Test for Adherent Point\"", "url": "https://proofwiki.org/wiki/Basis_Test_for_Adherent_Point", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_19046_28182b0560 : ∀ {S : Type*} [TopologicalSpace S] (B : Set (Set S)), TopologicalSpace.IsTopologicalBasis B → ∀ (H : Set S) (x : S), x ∈ closure H ↔ ∀ U ∈ B, x ∈ U → (H ∩ U).Nonempty := by
  intro S _ B hB H x
  rw [mem_closure_iff]
  constructor
  · intro hx U hU hxU
    rcases hx U (hB.isOpen hU) hxU with ⟨y, hyU, hyH⟩
    exact ⟨y, hyH, hyU⟩
  · intro h V hV hxV
    rcases hB.isOpen_iff.mp hV x hxV with ⟨U, hUB, hxU, hUV⟩
    rcases h U hUB hxU with ⟨y, hyH, hyU⟩
    exact ⟨y, hUV hyU, hyH⟩
