module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Set of Affine Mappings on Real Line under Composition forms Group\"", "url": "https://proofwiki.org/wiki/Set_of_Affine_Mappings_on_Real_Line_under_Composition_forms_Group"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-vyzkxkkp.lean"], "exit": 0}, "proof_sha256": "df3f1b249c54d055fc86438c362d117cf14c401e2564e5baef31a022745371c1", "stored_at": "2026-11-24T13:00:26+00:00"}
-/

public section

/--
Let $S$ be the [[Definition:Set|set]] of all [[Definition:Real Function|real functions]] $f: \R \to \R$ of the form:
:$\forall x \in \R: \map f x = r x + s$
where $r \in \R_{\ne 0}$ and $s \in \R$
Let $\struct {S, \circ}$ be the [[Definition:Algebraic Structure|algebraic structure]] formed from $S$ and the [[Definition:Composition of Mappings|composition operation $\circ$]].
Then $\struct {S, \circ}$ is a [[Definition:Group|group]].

Citation: {"source": "ProofWiki, \"Set of Affine Mappings on Real Line under Composition forms Group\"", "url": "https://proofwiki.org/wiki/Set_of_Affine_Mappings_on_Real_Line_under_Composition_forms_Group", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18874_8317ff767c : ∃ G : Group {f : ℝ → ℝ // ∃ r : ℝ, r ≠ 0 ∧ ∃ s : ℝ, ∀ x : ℝ, f x = r * x + s}, letI : Group {f : ℝ → ℝ // ∃ r : ℝ, r ≠ 0 ∧ ∃ s : ℝ, ∀ x : ℝ, f x = r * x + s} := G; ∀ f g : {f : ℝ → ℝ // ∃ r : ℝ, r ≠ 0 ∧ ∃ s : ℝ, ∀ x : ℝ, f x = r * x + s}, ((f * g : {f : ℝ → ℝ // ∃ r : ℝ, r ≠ 0 ∧ ∃ s : ℝ, ∀ x : ℝ, f x = r * x + s}).1) = fun x : ℝ => f.1 (g.1 x) := by
  let A := {f : ℝ → ℝ // ∃ r : ℝ, r ≠ 0 ∧ ∃ s : ℝ, ∀ x : ℝ, f x = r * x + s}
  let oneA : One A := ⟨⟨fun x : ℝ => x, 1, one_ne_zero, 0, by
    intro x
    simp⟩⟩
  let mulA : Mul A := ⟨fun f g => ⟨fun x : ℝ => f.1 (g.1 x), by
    obtain ⟨r, hr, s, hf⟩ := f.2
    obtain ⟨q, hq, t, hg⟩ := g.2
    refine ⟨r * q, mul_ne_zero hr hq, r * t + s, ?_⟩
    intro x
    change f.1 (g.1 x) = r * q * x + (r * t + s)
    rw [hf, hg]
    ring⟩⟩
  let invA : Inv A := ⟨fun f =>
    let r := Classical.choose f.2
    let hr := (Classical.choose_spec f.2).1
    let s := Classical.choose (Classical.choose_spec f.2).2
    ⟨fun x : ℝ => r⁻¹ * x + -(r⁻¹ * s),
      ⟨r⁻¹, inv_ne_zero hr, -(r⁻¹ * s), by intro x; rfl⟩⟩⟩
  let G : Group A := @Group.ofLeftAxioms A mulA invA oneA
    (fun a b c => by
      change mulA.mul (mulA.mul a b) c = mulA.mul a (mulA.mul b c)
      apply Subtype.ext
      rfl)
    (fun a => by
      change mulA.mul oneA.one a = a
      apply Subtype.ext
      rfl)
    (fun a => by
      change mulA.mul (invA.inv a) a = oneA.one
      apply Subtype.ext
      funext x
      let r := Classical.choose a.2
      have hr : r ≠ 0 := (Classical.choose_spec a.2).1
      let s := Classical.choose (Classical.choose_spec a.2).2
      have hs : ∀ x : ℝ, a.1 x = r * x + s :=
        Classical.choose_spec (Classical.choose_spec a.2).2
      change r⁻¹ * a.1 x + -(r⁻¹ * s) = x
      rw [hs]
      field_simp [hr]; ring)
  refine ⟨G, ?_⟩
  intro f g
  rfl
