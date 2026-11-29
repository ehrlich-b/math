module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Integer Addition is Well-Defined\"", "url": "https://proofwiki.org/wiki/Integer_Addition_is_Well-Defined"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-q9i8tu0z.lean"], "exit": 0}, "proof_sha256": "519295d5cdbebd807423e0144777bac24c5ae575674fb007fb48bf5b12f56f75", "stored_at": "2026-11-24T13:00:40+00:00"}
-/

public section

/--
Let $\struct {\N, +}$ be the [[Natural Numbers under Addition form Commutative Semigroup|semigroup of natural numbers under addition]].
Let $\struct {\N \times \N, \oplus}$ be the [[Definition:External Direct Product|(external) direct product]] of $\struct {\N, +}$ with itself, where $\oplus$ is the [[Definition:Operation Induced by Direct Product|operation on $\N \times \N$ induced by $+$ on $\N$]].
Let $\boxtimes$ be the [[Definition:Cross-Relation|cross-relation]] defined on $\N \times \N$ by:
:$\tuple {x_1, y_1} \boxtimes \tuple {x_2, y_2} \iff x_1 + y_2 = x_2 + y_1$
Let $\eqclass {x, y} {}$ denote the [[Equivalence Classes of Cross-Relation on Natural Numbers|equivalence class of $\tuple {x, y}$ under $\boxtimes$]].
The operation $\oplus$ on these [[Definition:Equivalence Class|equivalence classes]] is [[Definition:Well-Defined Operation|well-defined]], in the sense that:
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
      | l = \eqclass {a_1, b_1} {} \oplus \eqclass {c_1, d_1} {}
      | r = \eqclass {a_2, b_2} {} \oplus \eqclass {c_2, d_2} {}
      | c =
}}
{{end-eqn}}

Citation: {"source": "ProofWiki, \"Integer Addition is Well-Defined\"", "url": "https://proofwiki.org/wiki/Integer_Addition_is_Well-Defined", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5049_3bedb10098 : ∀ a₁ b₁ a₂ b₂ c₁ d₁ c₂ d₂ : ℕ,
  a₁ + b₂ = a₂ + b₁ →
  c₁ + d₂ = c₂ + d₁ →
  (a₁ + c₁) + (b₂ + d₂) = (a₂ + c₂) + (b₁ + d₁) := by
  intros
  omega
