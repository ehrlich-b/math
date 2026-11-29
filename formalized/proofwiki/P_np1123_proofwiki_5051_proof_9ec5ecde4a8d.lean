module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Multiplication of Cross-Relation Equivalence Classes on Natural Numbers is Well-Defined\"", "url": "https://proofwiki.org/wiki/Multiplication_of_Cross-Relation_Equivalence_Classes_on_Natural_Numbers_is_Well-Defined"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-37g31rwi.lean"], "exit": 0}, "proof_sha256": "9ec5ecde4a8d1b661a786a5891e54c44908bd6513f8d2d237bdd11b2595ac69b", "stored_at": "2026-11-24T14:00:26+00:00"}
-/

public section

/--
Let $\struct {\N, +}$ be the [[Natural Numbers under Addition form Commutative Semigroup|semigroup of natural numbers under addition]].
Let $\struct {\N \times \N, \oplus}$ be the [[Definition:External Direct Product|(external) direct product]] of $\struct {\N, +}$ with itself, where $\oplus$ is the [[Definition:Operation Induced by Direct Product|operation on $\N \times \N$ induced by $+$ on $\N$]].
Let $\boxtimes$ be the [[Definition:Cross-Relation|cross-relation]] defined on $\N \times \N$ by:
:$\tuple {x_1, y_1} \boxtimes \tuple {x_2, y_2} \iff x_1 + y_2 = x_2 + y_1$
Let $\eqclass {x, y} {}$ denote the [[Equivalence Classes of Cross-Relation on Natural Numbers|equivalence class of $\tuple {x, y}$ under $\boxtimes$]].
Let $\otimes$ be the [[Definition:Binary Operation|binary operation]] defined on these [[Definition:Equivalence Class|equivalence classes]] as:
:$\forall \eqclass {a, b} {}, \eqclass {c, d} {} \in \N \times \N: \eqclass {a, b} {} \otimes \eqclass {c, d} {} = \eqclass {\tuple {a \cdot c} + \tuple {b \cdot d}, \tuple {a \cdot d} + \tuple {b \cdot c} } {}$
where $a \cdot c$ denotes [[Definition:Natural Number Multiplication|natural number multiplication]] between $a$ and $c$.
{{WIP|Introduce the language of the [[Definition:Quotient Set]].}}
The operation $\otimes$ on these [[Definition:Equivalence Class|equivalence classes]] is [[Definition:Well-Defined Operation|well-defined]], in the sense that:
{{begin-eqn}}
{{eqn | l = \eqclass {a_1, b_1} {}
      | r = \eqclass {a_2, b_2} {}
      | c =
}}
{{eqn | l = \eqclass {c_1, d_1} {}
      | r = \eqclass {c_2, d_2} {}
      | c =
}}
{{eqn | ll= \leadsto
      | l = \eqclass {a_1, b_1} {} \otimes \eqclass {c_1, d_1} {}
      | r = \eqclass {a_2, b_2} {} \otimes \eqclass {c_2, d_2} {}
      | c =
}}
{{end-eqn}}

Citation: {"source": "ProofWiki, \"Multiplication of Cross-Relation Equivalence Classes on Natural Numbers is Well-Defined\"", "url": "https://proofwiki.org/wiki/Multiplication_of_Cross-Relation_Equivalence_Classes_on_Natural_Numbers_is_Well-Defined", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5051_4f924dac0f : ∀ a1 b1 a2 b2 c1 d1 c2 d2 : ℕ,
    a1 + b2 = a2 + b1 →
    c1 + d2 = c2 + d1 →
    (a1 * c1 + b1 * d1) + (a2 * d2 + b2 * c2) =
      (a2 * c2 + b2 * d2) + (a1 * d1 + b1 * c1) := by
  intro a1 b1 a2 b2 c1 d1 c2 d2 h1 h2
  nlinarith [h1, h2]
