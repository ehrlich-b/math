module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Quotient Structure on Subset Product\"", "url": "https://proofwiki.org/wiki/Quotient_Structure_on_Subset_Product"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-yzuaj4g6.lean"], "exit": 0}, "proof_sha256": "82e9c1ef4245d5aed59e7bcf175ae9ec04f49083ca963ba0ed30b87990581e3f", "stored_at": "2026-11-24T15:01:05+00:00"}
-/

public section

/--
Let $\left({S, \circ}\right)$ be an [[Definition:Algebraic Structure|algebraic structure]].
Let $\mathcal R$ be a [[Definition:Congruence Relation|congruence]] for $\circ$ on $S$.
Then:
:$\forall X, Y \in S / \mathcal R: X \circ_\mathcal P Y \subseteq X \circ_\mathcal R Y$
where:
: $S / \mathcal R$ is the [[Definition:Quotient Set|quotient of $S$ by $\mathcal R$]]
: $\circ_\mathcal P$ is the [[Definition:Subset Product|operation induced on $\mathcal P \left({S}\right)$ by $\circ$]]
: $\circ_\mathcal R$ is the [[Definition:Operation Induced on Quotient Set|operation induced on $S / \mathcal R$ by $\circ$]]

Citation: {"source": "ProofWiki, \"Quotient Structure on Subset Product\"", "url": "https://proofwiki.org/wiki/Quotient_Structure_on_Subset_Product", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_361_04d0241f28 : ∀ (S : Type*) (circ : S → S → S) (R : S → S → Prop), Equivalence R → (∀ a b c d, R a c → R b d → R (circ a b) (circ c d)) → ∀ x y : S, ({z : S | ∃ a b : S, R x a ∧ R y b ∧ z = circ a b} : Set S) ⊆ {z : S | R (circ x y) z} := by
  intro S circ R hEquiv hcong x y z
  rintro ⟨a, b, hxa, hyb, rfl⟩
  exact hcong x y a b hxa hyb
