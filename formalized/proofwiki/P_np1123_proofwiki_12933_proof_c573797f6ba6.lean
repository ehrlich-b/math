module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Characterization of Prime Ideal\"", "url": "https://proofwiki.org/wiki/Characterization_of_Prime_Ideal"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-sj8m6bn4.lean"], "exit": 0}, "proof_sha256": "c573797f6ba6cbbec5304bb35a7d4988d2d4e41077325e2ae4c7686d083b74ed", "stored_at": "2026-11-24T15:00:55+00:00"}
-/

public section

/--
Let $L = \struct {S, \wedge, \preceq}$ be a [[Definition:Meet Semilattice|meet semilattice]].
Let $I$ be an [[Definition:Proper Subset|proper]] [[Definition:Ideal (Order Theory)|ideal]] in $L$.
Then
:$I$ is a [[Definition:Prime Ideal (Order Theory)|prime ideal]]
{{iff}}
:$\forall x, y \in S: \paren {x \wedge y \in I \implies x \in I \lor y \in I}$

Citation: {"source": "ProofWiki, \"Characterization of Prime Ideal\"", "url": "https://proofwiki.org/wiki/Characterization_of_Prime_Ideal", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12933_c2df21a023 : ∀ {S : Type*} [SemilatticeInf S] (I : Order.Ideal S), (I : Set S) ≠ Set.univ → (I.IsPrime ↔ ∀ x y : S, x ⊓ y ∈ I → x ∈ I ∨ y ∈ I) := by
  intro S _ I hI
  have hproper : I.IsProper := ⟨hI⟩
  exact ⟨(fun h x y hxy => h.mem_or_mem hxy),
    fun h => @Order.Ideal.IsPrime.of_mem_or_mem S (inferInstance) I hproper
      (fun {x y} hxy => h x y hxy)⟩
