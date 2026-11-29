module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Partition Topology is not T1\"", "url": "https://proofwiki.org/wiki/Partition_Topology_is_not_T1"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zx9766nt.lean"], "exit": 0}, "proof_sha256": "24042cc82be89c4097570f55080a840aae6d282e3375b2b23a04f21982b953c2", "stored_at": "2026-11-24T13:00:38+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]] and let $\PP$ be a [[Definition:Partition (Set Theory)|partition]] on $S$ which is not the [[Definition:Partition of Singletons|(trivial) partition of singletons]].
Let $T = \struct {S, \tau}$ be the [[Definition:Partition Space|partition space]] whose [[Basis for Partition Topology|basis]] is $\PP$.
Then $T$ is not a [[Definition:T1 Space|$T_1$ (Fréchet) space]].

Citation: {"source": "ProofWiki, \"Partition Topology is not T1\"", "url": "https://proofwiki.org/wiki/Partition_Topology_is_not_T1", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15229_225983a43d : ∀ {α : Type*} (P : Set (Set α)), (∀ U ∈ P, U.Nonempty) → (∀ x : α, ∃ U ∈ P, x ∈ U) → (∀ U ∈ P, ∀ V ∈ P, U = V ∨ Disjoint U V) → (∃ U ∈ P, ∃ x ∈ U, ∃ y ∈ U, x ≠ y) → ¬ @T1Space α (TopologicalSpace.generateFrom P) := by
  intro α P hne hcover hpart hnon hT1
  let : TopologicalSpace α := TopologicalSpace.generateFrom P
  let : T1Space α := hT1
  obtain ⟨U, hUP, x, hx, y, hy, hxy⟩ := hnon
  have hopen : IsOpen (({y} : Set α)ᶜ) := isClosed_singleton.isOpen_compl
  have hxcomp : x ∈ ({y} : Set α)ᶜ := by simpa using hxy
  have hproperty : ∀ {O : Set α}, TopologicalSpace.GenerateOpen P O →
      ∀ z ∈ O, ∃ V ∈ P, z ∈ V ∧ V ⊆ O := by
    intro O hO
    induction hO with
    | basic s hs =>
        intro z hz
        exact ⟨s, hs, hz, subset_rfl⟩
    | univ =>
        intro z hz
        obtain ⟨V, hV, hzV⟩ := hcover z
        exact ⟨V, hV, hzV, fun _ _ => Set.mem_univ _⟩
    | inter s t hs ht ihs iht =>
        intro z hz
        obtain ⟨V, hV, hzV, hVs⟩ := ihs z hz.1
        obtain ⟨W, hW, hzW, hWt⟩ := iht z hz.2
        rcases hpart V hV W hW with hEq | hDis
        · rw [← hEq] at hWt
          exact ⟨V, hV, hzV, fun a ha => ⟨hVs ha, hWt ha⟩⟩
        · exact (Set.disjoint_left.mp hDis hzV hzW).elim
    | sUnion S hS ih =>
        intro z hz
        obtain ⟨s, hs, hzs⟩ := hz
        obtain ⟨V, hV, hzV, hVs⟩ := ih s hs z hzs
        exact ⟨V, hV, hzV, fun a ha => Set.mem_sUnion.mpr ⟨s, hs, hVs ha⟩⟩
  change TopologicalSpace.GenerateOpen P (({y} : Set α)ᶜ) at hopen
  obtain ⟨V, hV, hxV, hVcomp⟩ := hproperty hopen x hxcomp
  have hyV : y ∈ V := by
    rcases hpart U hUP V hV with hEq | hDis
    · rw [← hEq]
      exact hy
    · exact (Set.disjoint_left.mp hDis hx hxV).elim
  have : y ∈ ({y} : Set α)ᶜ := hVcomp hyV
  simp at this
