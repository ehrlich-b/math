module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Fort Space is not Extremally Disconnected\"", "url": "https://proofwiki.org/wiki/Fort_Space_is_not_Extremally_Disconnected"}
Model: gpt-6-luna
Run ID: chunk-1124-093554-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-5w4u6_nc.lean"], "exit": 0}, "proof_sha256": "ff2eed6e4959dbf68ca6c75cf44359663cb76448d1402d911f8aecd2827493dc", "stored_at": "2026-11-24T16:00:54+00:00"}
-/

public section

/--
Let $T = \struct {S, \tau_p}$ be a [[Definition:Fort Space|Fort space]] on an [[Definition:Infinite Set|infinite set]] $S$.
Then $T$ is not an [[Definition:Extremally Disconnected Space|extremally disconnected space]].

Citation: {"source": "ProofWiki, \"Fort Space is not Extremally Disconnected\"", "url": "https://proofwiki.org/wiki/Fort_Space_is_not_Extremally_Disconnected", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3365_18634f3e6c : ∀ (S : Type*) [Infinite S] (p : S) [TopologicalSpace S], (∀ U : Set S, IsOpen U ↔ p ∉ U ∨ (Uᶜ).Finite) → ¬ (∀ U : Set S, IsOpen U → IsOpen (closure U)) := by
  classical
  intro S hS p T hT hED
  let f : ℕ ↪ S := Infinite.natEmbedding S
  let A : Set S := Set.range (fun n : ℕ => f (2 * n)) \ {p}
  let B : Set S := Set.range (fun n : ℕ => f (2 * n + 1)) \ {p}
  have hEven : Function.Injective (fun n : ℕ => f (2 * n)) := by
    intro m n h
    have heq : 2 * m = 2 * n := f.injective h
    omega
  have hOdd : Function.Injective (fun n : ℕ => f (2 * n + 1)) := by
    intro m n h
    have heq : 2 * m + 1 = 2 * n + 1 := f.injective h
    omega
  have hAi : A.Infinite := by
    apply (Set.infinite_range_of_injective hEven).sdiff
    exact Set.finite_singleton p
  have hBi : B.Infinite := by
    apply (Set.infinite_range_of_injective hOdd).sdiff
    exact Set.finite_singleton p
  have hpA : p ∉ A := by simp [A]
  have hAo : IsOpen A := (hT A).2 (Or.inl hpA)
  have hDisj : ∀ x ∈ A, x ∉ B := by
    intro x hxA hxB
    rcases hxA with ⟨⟨m, hm⟩, _⟩
    rcases hxB with ⟨⟨n, hn⟩, _⟩
    have heq : 2 * m = 2 * n + 1 := f.injective (hm.trans hn.symm)
    omega
  have hpCl : p ∈ closure A := by
    rw [mem_closure_iff]
    intro U hU hpU
    have hUc : Uᶜ.Finite := ((hT U).1 hU).resolve_left (by
      intro h
      exact h hpU)
    by_contra hEmpty
    have hSub : A ⊆ Uᶜ := by
      intro x hxA
      by_contra hxU
      exact hEmpty ⟨x, by simpa using hxU, hxA⟩
    exact hAi (hUc.subset hSub)
  have hBCl : ∀ x ∈ B, x ∉ closure A := by
    intro x hxB hxCl
    have hxne : x ≠ p := by simpa using hxB.2
    have hsingle : IsOpen ({x} : Set S) :=
      (hT {x}).2 (Or.inl (by simpa using hxne.symm))
    rw [mem_closure_iff] at hxCl
    obtain ⟨y, hyU, hyA⟩ := hxCl {x} hsingle (by simp)
    have : y = x := by simpa using hyU
    subst y
    exact hDisj x hyA hxB
  have hClInf : (closure A)ᶜ.Infinite := hBi.mono (fun x hx => hBCl x hx)
  have hClo : IsOpen (closure A) := hED A hAo
  rcases (hT (closure A)).1 hClo with hnot | hfin
  · exact hnot hpCl
  · exact hClInf hfin
