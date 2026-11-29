module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Quotient Group of Ideal is Coset Space\"", "url": "https://proofwiki.org/wiki/Quotient_Group_of_Ideal_is_Coset_Space"}
Model: gpt-6-luna
Run ID: chunk-1124-084435-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-yukp24o0.lean"], "exit": 0}, "proof_sha256": "db2b6110112c19048dbc7f5f258d4f613364cf2838f64335c97d8221f89e98c4", "stored_at": "2026-11-24T15:00:51+00:00"}
-/

public section

/--
Let $\struct {R, +, \circ}$ be a [[Definition:Ring (Abstract Algebra)|ring]].
Let $J$ be an [[Definition:Ideal of Ring|ideal]] of $R$.
Let $\struct {R / J, +}$ be the [[Definition:Quotient Group|quotient group]] of $\struct {R, +}$ by $\struct {J, +}$.
Then each element of $\struct {R / J, +}$ is a [[Definition:Coset|coset]] of $J$ in $R$, that is, is of the form $x + J = \set {x + j: j \in J}$ for some $x \in R$.
The rule of addition of these [[Definition:Coset|cosets]] is: $\paren {x + J} + \paren {y + J} = \paren {x + y} + J$.
The [[Definition:Identity Element|identity]] of $\struct {R / J, +}$ is $J$ and for each $x \in R$, the [[Definition:Inverse Element|inverse]] of $x + J$ is $\paren {-x} + J$.

Citation: {"source": "ProofWiki, \"Quotient Group of Ideal is Coset Space\"", "url": "https://proofwiki.org/wiki/Quotient_Group_of_Ideal_is_Coset_Space", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_524_3efb139962 : ∀ (R : Type*) [Ring R] (J : Ideal R), (∀ q : Quotient (QuotientAddGroup.leftRel J.toAddSubgroup), ∃ x : R, QuotientAddGroup.mk' J.toAddSubgroup x = q) ∧ (∀ x y : R, QuotientAddGroup.mk' J.toAddSubgroup x + QuotientAddGroup.mk' J.toAddSubgroup y = QuotientAddGroup.mk' J.toAddSubgroup (x + y)) ∧ (∀ x : R, QuotientAddGroup.mk' J.toAddSubgroup 0 + QuotientAddGroup.mk' J.toAddSubgroup x = QuotientAddGroup.mk' J.toAddSubgroup x ∧ QuotientAddGroup.mk' J.toAddSubgroup x + QuotientAddGroup.mk' J.toAddSubgroup 0 = QuotientAddGroup.mk' J.toAddSubgroup x) ∧ (∀ x : R, -QuotientAddGroup.mk' J.toAddSubgroup x = QuotientAddGroup.mk' J.toAddSubgroup (-x)) := by
  intro R _ J
  refine ⟨QuotientAddGroup.mk'_surjective _, ?_, ?_, ?_⟩
  · intro x y
    exact (QuotientAddGroup.mk' J.toAddSubgroup).map_add x y
  · intro x
    constructor <;> simp
  · intro x
    exact ((QuotientAddGroup.mk' J.toAddSubgroup).map_neg x).symm
