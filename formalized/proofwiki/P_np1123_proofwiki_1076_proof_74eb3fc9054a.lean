module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Intersection of All Division Subrings is Prime Subfield\"", "url": "https://proofwiki.org/wiki/Intersection_of_All_Division_Subrings_is_Prime_Subfield"}
Model: gpt-6-luna
Run ID: chunk-1124-080259-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-equufe20.lean"], "exit": 0}, "proof_sha256": "74eb3fc9054a031be974a45279226d9712863fd3cc4add1936e06ceac2d1a616", "stored_at": "2026-11-24T14:00:30+00:00"}
-/

public section

/--
Let $\struct {K, +, \circ}$ be a [[Definition:Division Ring|division ring]].
Let $P$ be the [[Definition:Set Intersection|intersection]] of the [[Definition:Set|set]] of all [[Definition:Division Subring|division subrings]] of $K$.
Then $P$ is the [[Definition:Prime Subfield|prime subfield]] of $K$.

Citation: {"source": "ProofWiki, \"Intersection of All Division Subrings is Prime Subfield\"", "url": "https://proofwiki.org/wiki/Intersection_of_All_Division_Subrings_is_Prime_Subfield", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1076_a1181d381e : ∀ (K : Type*) [DivisionRing K],
      let P : Set K := {x | ∀ S : Subring K,
        (∀ y : K, y ∈ S → y ≠ 0 → y⁻¹ ∈ S) → x ∈ S}
      (∀ x : K, x ∈ P → x ≠ 0 → x⁻¹ ∈ P) ∧
        ∀ S : Subring K, (∀ y : K, y ∈ S → y ≠ 0 → y⁻¹ ∈ S) →
          ∀ x : K, x ∈ P → x ∈ S := by
  intro K inst
  dsimp
  constructor
  · intro x hx hx0 S hS
    exact hS x (hx S hS) hx0
  · exact fun S hS x hx => hx S hS
