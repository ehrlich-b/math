module

public import Mathlib

/-!
Source citation: {"license": "GFDL-1.2", "source": "Stacks Project, Tag 0377", "url": "https://stacks.math.columbia.edu/tag/0377"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-jd2ru8dn.lean"], "exit": 0}, "proof_sha256": "a5bfb763c5cd7779bff195eae28a936464b66102b6a2b06a76e9a82222a9a621", "stored_at": "2026-11-24T16:01:15+00:00"}
-/

public section

/--
Let $f : X \to Y$ be a continuous map of topological spaces.
Assume that
\begin{enumerate}
\item all fibres of $f$ are connected, and
\item a set $T \subset Y$ is closed if and only if $f^{-1}(T)$ is closed.
\end{enumerate}
Then $f$ induces a bijection between the sets of connected
components of $X$ and $Y$.

Citation: {"source": "Stacks Project, Tag 0377", "url": "https://stacks.math.columbia.edu/tag/0377", "license": "GFDL-1.2"}
-/
theorem stx1123_0377_5ded7d895d : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y), Continuous f → (∀ y : Y, IsConnected (f ⁻¹' ({y} : Set Y))) → (∀ T : Set Y, IsClosed T ↔ IsClosed (f ⁻¹' T)) → ∃ g : {C : Set X // IsConnected C ∧ ∀ D : Set X, C ⊆ D → IsConnected D → D = C} → {E : Set Y // IsConnected E ∧ ∀ F : Set Y, E ⊆ F → IsConnected F → F = E}, (∀ C, (g C : Set Y) = f '' (C : Set X)) ∧ Function.Bijective g := by
  intro X Y _ _ f hf hfib hcl
  let PX := {C : Set X // IsConnected C ∧ ∀ D : Set X, C ⊆ D → IsConnected D → D = C}
  let PY := {E : Set Y // IsConnected E ∧ ∀ F : Set Y, E ⊆ F → IsConnected F → F = E}
  have hq : Topology.IsCoinducing f :=
    Topology.isCoinducing_iff_isClosed.mpr (fun T => (hcl T).symm)
  let x : PX → X := fun C => Classical.choose C.2.1.1
  have hx (C : PX) : x C ∈ (C : Set X) := Classical.choose_spec C.2.1.1
  have hc (C : PX) : (C : Set X) = connectedComponent (x C) := by
    have h := C.2.2 _ (C.2.1.subset_connectedComponent (hx C))
      isConnected_connectedComponent
    exact h.symm
  let g : PX → PY := fun C =>
    ⟨connectedComponent (f (x C)), isConnected_connectedComponent, fun F hsub hF =>
      (hF.subset_connectedComponent (hsub mem_connectedComponent)).antisymm hsub⟩
  have himage (C : PX) : (g C : Set Y) = f '' (C : Set X) := by
    change connectedComponent (f (x C)) = f '' (C : Set X)
    rw [hc C]
    exact (hq.image_connectedComponent hfib (x C)).symm
  have hinj : Function.Injective g := by
    intro C C' h
    apply Subtype.ext
    have hcc : connectedComponent (f (x C)) = connectedComponent (f (x C')) := by
      exact congrArg Subtype.val h
    have hy : f (x C') ∈ connectedComponent (f (x C)) := hcc ▸ mem_connectedComponent
    have hx' : x C' ∈ connectedComponent (x C) := by
      rw [← hq.preimage_connectedComponent hfib (x C)]
      change f (x C') ∈ connectedComponent (f (x C))
      exact hy
    calc
      (C : Set X) = connectedComponent (x C) := hc C
      _ = connectedComponent (x C') := connectedComponent_eq hx'
      _ = (C' : Set X) := (hc C').symm
  have hsurj : Function.Surjective g := by
    intro E
    obtain ⟨y, hy⟩ := E.2.1.nonempty
    obtain ⟨z, hz⟩ := (hfib y).nonempty
    have hzy : f z = y := by simpa using hz
    let C : PX := ⟨connectedComponent z, isConnected_connectedComponent, fun D hsub hD =>
      (hD.subset_connectedComponent (hsub mem_connectedComponent)).antisymm hsub⟩
    have hzC : x C ∈ connectedComponent z := hx C
    have hcomp : connectedComponent z = connectedComponent (x C) := connectedComponent_eq hzC
    have hfc : connectedComponent (f z) = connectedComponent (f (x C)) := by
      calc
        connectedComponent (f z) = f '' connectedComponent z :=
          (hq.image_connectedComponent hfib z).symm
        _ = f '' connectedComponent (x C) := congrArg (fun s : Set X => f '' s) hcomp
        _ = connectedComponent (f (x C)) := hq.image_connectedComponent hfib (x C)
    have hE : (E : Set Y) = connectedComponent y := by
      have h := E.2.2 _ (E.2.1.subset_connectedComponent hy) isConnected_connectedComponent
      exact h.symm
    refine ⟨C, ?_⟩
    apply Subtype.ext
    change connectedComponent (f (x C)) = (E : Set Y)
    rw [hE]
    calc
      connectedComponent (f (x C)) = connectedComponent (f z) := hfc.symm
      _ = connectedComponent y := congrArg connectedComponent hzy
  exact ⟨g, himage, hinj, hsurj⟩
