module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Equivalence of Definitions of Final Topology\"", "url": "https://proofwiki.org/wiki/Equivalence_of_Definitions_of_Final_Topology"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-cxlql2qn.lean"], "exit": 0}, "proof_sha256": "6e0a90ad97ddb621bffb338a9ed9429829413ad9d090f48449352e897db50f55", "stored_at": "2026-11-24T12:00:43+00:00"}
-/

public section

/--
Let $X$ be a [[Definition:Set|set]].
Let $I$ be an [[Definition:Indexing Set|indexing set]].
Let $\family {\struct {Y_i, \tau_i} }_{i \mathop \in I}$ be an [[Definition:Indexed Family|indexed family]] of [[Definition:Topological Space|topological spaces]] [[Definition:Indexing Set|indexed]] by $I$.
Let $\family {f_i: Y_i \to X}_{i \mathop \in I}$ be an [[Definition:Indexed Family|indexed family]] of [[Definition:Mapping|mappings]] [[Definition:Indexing Set|indexed]] by $I$.
{{TFAE|def = Final Topology}}

Citation: {"source": "ProofWiki, \"Equivalence of Definitions of Final Topology\"", "url": "https://proofwiki.org/wiki/Equivalence_of_Definitions_of_Final_Topology", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18525_e58c78c5da : ∀ {X : Type u} {I : Type v} {Y : I → Type w} (τi : ∀ i, TopologicalSpace (Y i)) (f : ∀ i, Y i → X) (τ : TopologicalSpace X), (∀ U : Set X, @IsOpen X τ U ↔ ∀ i, @IsOpen (Y i) (τi i) (f i ⁻¹' U)) ↔ ∀ {Z : Type*} (τZ : TopologicalSpace Z) (g : X → Z), @Continuous X Z τ τZ g ↔ ∀ i, @Continuous (Y i) Z (τi i) τZ (g ∘ f i) := by
  intro X I Y τi f τ
  constructor
  · intro h Z τZ g
    have hf : ∀ i, @Continuous (Y i) X (τi i) τ (f i) := by
      intro i
      rw [continuous_def]
      intro U hU
      exact (h U).mp hU i
    constructor
    · intro hg i
      exact hg.comp (hf i)
    · intro hg
      rw [continuous_def]
      intro V hV
      apply (h (g ⁻¹' V)).mpr
      intro i
      exact (continuous_def.mp (hg i)) V hV
  · intro h U
    classical
    let τB : TopologicalSpace (ULift.{u_1} Bool) :=
      TopologicalSpace.generateFrom ({({ULift.up true} : Set (ULift.{u_1} Bool))})
    let g : X → ULift.{u_1} Bool := fun x => ULift.up (if x ∈ U then true else false)
    have hpre : g ⁻¹' ({ULift.up true} : Set (ULift.{u_1} Bool)) = U := by
      ext x
      simp [g]
    have hprei (i : I) : (g ∘ f i) ⁻¹' ({ULift.up true} : Set (ULift.{u_1} Bool)) =
        f i ⁻¹' U := by
      ext y
      simp [g]
    have h1 : @Continuous X (ULift.{u_1} Bool) τ τB g ↔ @IsOpen X τ U := by
      rw [continuous_generateFrom_iff]
      simp only [Set.mem_singleton_iff, forall_eq]
      rw [hpre]
    have h2 : (∀ i, @Continuous (Y i) (ULift.{u_1} Bool) (τi i) τB (g ∘ f i)) ↔
        ∀ i, @IsOpen (Y i) (τi i) (f i ⁻¹' U) := by
      constructor
      · intro hc i
        have hi := (continuous_generateFrom_iff.mp (hc i))
            ({ULift.up true} : Set (ULift.{u_1} Bool)) (by simp)
        rw [hprei i] at hi
        exact hi
      · intro hc i
        apply continuous_generateFrom_iff.mpr
        intro s hs
        have hs' : s = ({ULift.up true} : Set (ULift.{u_1} Bool)) := by simpa using hs
        subst s
        rw [hprei i]
        exact hc i
    exact h1.symm.trans (@h (ULift.{u_1} Bool) τB g) |>.trans h2
