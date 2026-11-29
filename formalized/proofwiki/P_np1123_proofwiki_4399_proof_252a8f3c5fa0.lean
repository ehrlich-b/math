module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Isomorphism Preserves Groups\"", "url": "https://proofwiki.org/wiki/Isomorphism_Preserves_Groups"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-rgi74nyz.lean"], "exit": 0}, "proof_sha256": "252a8f3c5fa052e3ba9940337756e34540257e41be1e444e2b5707aaafae29dd", "stored_at": "2026-11-24T13:00:28+00:00"}
-/

public section

/--
Let $\left({S, \circ}\right)$ and $\left({T, *}\right)$ be [[Definition:Algebraic Structure|algebraic structures]].
Let $\phi: \left({S, \circ}\right) \to \left({T, *}\right)$ be an [[Definition:Isomorphism (Abstract Algebra)|isomorphism]].
If $\left({S, \circ}\right)$ is a [[Definition:Group|group]], then so is $\left({T, *}\right)$.

Citation: {"source": "ProofWiki, \"Isomorphism Preserves Groups\"", "url": "https://proofwiki.org/wiki/Isomorphism_Preserves_Groups", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4399_010dd10368 : ∀ {S T : Type*} [Group S] [Mul T], (e : S ≃* T) → ∃ g : Group T, let mulT : T → T → T := @Mul.mul T (inferInstance : Mul T); letI : Group T := g; ∀ x y : T, mulT x y = x * y := by
  intro S T hS hT e
  let oneT : One T := ⟨e 1⟩
  let invT : Inv T := ⟨fun x => e ((e.symm x)⁻¹)⟩
  have hm (a b : S) : e a * e b = e (a * b) := (e.map_mul a b).symm
  have he (x : T) : e (e.symm x) = x := e.apply_symm_apply x
  refine ⟨@Group.ofLeftAxioms T hT invT oneT ?_ ?_ ?_, ?_⟩
  · intro x y z
    calc
      (x * y) * z = (e (e.symm x) * e (e.symm y)) * e (e.symm z) := by rw [he x, he y, he z]
      _ = e ((e.symm x * e.symm y) * e.symm z) := by rw [hm, hm]
      _ = e (e.symm x * (e.symm y * e.symm z)) := by rw [mul_assoc]
      _ = e (e.symm x) * (e (e.symm y) * e (e.symm z)) := by rw [← hm, ← hm]
      _ = x * (y * z) := by rw [he x, he y, he z]
  · intro x
    change e 1 * x = x
    calc
      e 1 * x = e 1 * e (e.symm x) := congrArg (fun t => e 1 * t) (he x).symm
      _ = e (1 * e.symm x) := hm _ _
      _ = e (e.symm x) := by rw [one_mul]
      _ = x := he x
  · intro x
    change e ((e.symm x)⁻¹) * x = e 1
    calc
      e ((e.symm x)⁻¹) * x = e ((e.symm x)⁻¹) * e (e.symm x) := congrArg (fun t => e ((e.symm x)⁻¹) * t) (he x).symm
      _ = e ((e.symm x)⁻¹ * e.symm x) := hm _ _
      _ = e 1 := by rw [inv_mul_cancel]
  · intro mulT x y
    rfl
