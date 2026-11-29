module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Product of Units of Integral Domain with Finite Number of Units\"", "url": "https://proofwiki.org/wiki/Product_of_Units_of_Integral_Domain_with_Finite_Number_of_Units"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-7l27wyya.lean"], "exit": 0}, "proof_sha256": "88547176b3f7e15cc27a801cfc14b50b8929af0b1eb8e7090b3c1ba5edadf7af", "stored_at": "2026-11-24T14:00:37+00:00"}
-/

public section

/--
Let $\struct {D, +, \circ}$ be an [[Definition:Integral Domain|integral domain]] whose [[Definition:Ring Zero|zero]] is $0_D$ and whose [[Definition:Unity of Ring|unity]] is $1_D$.
Let $D$ have a [[Definition:Finite Set|finite number]] of [[Definition:Unit of Ring|units]].
Let $U_D$ be the [[Definition:Set|set]] of [[Definition:Unit of Ring|units]] of $\struct {D, +, \circ}$.
Then:
:$\displaystyle \prod_{x \mathop \in U_D} x = -1_D$

Citation: {"source": "ProofWiki, \"Product of Units of Integral Domain with Finite Number of Units\"", "url": "https://proofwiki.org/wiki/Product_of_Units_of_Integral_Domain_with_Finite_Number_of_Units", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17240_e973f28813 : ∀ (D : Type*) [CommRing D] [IsDomain D] [Fintype Dˣ], (∏ x : Dˣ, (x : D)) = -1 := by
  classical
  intro D instRing instDomain instFinite
  have hrest :
      ∏ x ∈ Finset.univ.erase (-1 : Dˣ), (x : D) = 1 := by
    refine Finset.prod_involution (s := Finset.univ.erase (-1 : Dˣ))
      (f := fun x : Dˣ => (x : D)) (g := fun x _ => x⁻¹) ?_ ?_ ?_ ?_
    · intro a ha
      simp
    · intro a ha hne heq
      have hu : a * a = 1 := by
        calc
          a * a = a * a⁻¹ := congrArg (fun z : Dˣ => a * z) heq.symm
          _ = 1 := mul_inv_cancel a
      have hs : (a : D) * (a : D) = 1 := by
        have hh := congrArg (fun z : Dˣ => (z : D)) hu
        simpa using hh
      rcases (mul_self_eq_one_iff (a := (a : D))).mp hs with h | h
      · exact hne h
      · have haa : a = (-1 : Dˣ) := Units.ext h
        simp [haa] at ha
    · intro a ha
      rcases Finset.mem_erase.mp ha with ⟨hne, _⟩
      apply Finset.mem_erase.mpr
      constructor
      · intro h
        apply hne
        calc
          a = (a⁻¹)⁻¹ := by simp
          _ = (-1)⁻¹ := by rw [h]
          _ = -1 := by simp
      · exact Finset.mem_univ _
    · intro a ha
      simp
  calc
    (∏ x : Dˣ, (x : D)) =
        (∏ x ∈ Finset.univ.erase (-1 : Dˣ), (x : D)) * ((-1 : Dˣ) : D) := by
      rw [Finset.prod_erase_mul (s := Finset.univ)
        (f := fun x : Dˣ => (x : D)) (by simp)]
    _ = -1 := by simp [hrest]
