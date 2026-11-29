module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Pasting Lemma/Corollary 2\"", "url": "https://proofwiki.org/wiki/Pasting_Lemma/Corollary_2"}
Model: gpt-6-luna
Run ID: chunk-1124-084435-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-uuontv96.lean"], "exit": 0}, "proof_sha256": "9935ea5067dc7ad978d12e2cd662916622eb80aa9654dea378ae0913499161fc", "stored_at": "2026-11-24T15:00:50+00:00"}
-/

public section

/--
Let $\mathcal A = \left\{ {A_i: i \in I} \right\}$ be a [[Definition:Set of Sets|set of sets]] that are [[Definition:Open Set (Topology)|open]] in $X$.
Let $f: \bigcup \mathcal A \to Y$ be a [[Definition:Mapping|mapping]] such that:
:$\forall i \in I : f \restriction A_i$ is [[Definition:Continuous Mapping on Set|continuous]]
Then $f$ is [[Definition:Continuous Mapping on Set|continuous]] on $\bigcup \mathcal A$.

Citation: {"source": "ProofWiki, \"Pasting Lemma/Corollary 2\"", "url": "https://proofwiki.org/wiki/Pasting_Lemma/Corollary_2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_12243_024bf924e2 : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : Type*} (A : I → Set X),
    (∀ i, IsOpen (A i)) →
    ∀ (f : (⋃ i, A i) → Y),
      (∀ i, Continuous (fun x : A i =>
        f ⟨x.1, Set.mem_iUnion.mpr ⟨i, x.2⟩⟩)) →
      Continuous f := by
  intro X Y _ _ I A hA f hf
  classical
  let S : I → Set (⋃ i, A i) := fun i => {x | x.1 ∈ A i}
  have hS : ∀ i, IsOpen (S i) := fun i => (hA i).preimage continuous_subtypeVal
  have hlocal : ∀ i, ContinuousOn f (S i) := by
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have hg : Continuous (fun x : S i => (⟨x.1.1, x.2⟩ : A i)) :=
      Continuous.subtype_mk (continuous_subtypeVal.comp continuous_subtypeVal) (fun x => x.2)
    convert (hf i).comp hg using 1
    funext x
    apply congrArg f
    apply Subtype.ext
    rfl
  have hcover : (⋃ i, S i) = Set.univ := by
    ext x
    constructor
    · intro _
      simp
    · intro _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp x.2
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
  rw [← continuousOn_univ, ← hcover]
  exact ContinuousOn.iUnion_of_isOpen hlocal hS
