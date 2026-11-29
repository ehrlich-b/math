module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Odd Integers under Multiplication do not form Group\"", "url": "https://proofwiki.org/wiki/Odd_Integers_under_Multiplication_do_not_form_Group"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ahgilco7.lean"], "exit": 0}, "proof_sha256": "321b2fcf5d15f71284317e2171d80d5908fd59e412dcb47eace2e4b88d6e8217", "stored_at": "2026-11-24T12:00:33+00:00"}
-/

public section

/--
Let $S$ be the [[Definition:Set|set]] of [[Definition:Odd Integer|odd integers]]:
:$S = \set {x \in \Z: \exists n \in \Z: x = 2 n + 1}$
Let $\struct {S, \times}$ denote the [[Definition:Algebraic Structure|algebraic structure]] formed by $S$ under the [[Definition:Binary Operation|operation]] of [[Definition:Integer Multiplication|multiplication]].
Then $\struct {S, \times}$ is not a [[Definition:Group|group]].

Citation: {"source": "ProofWiki, \"Odd Integers under Multiplication do not form Group\"", "url": "https://proofwiki.org/wiki/Odd_Integers_under_Multiplication_do_not_form_Group", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16783_9cbb5c8f1a : let S := {x : ℤ // ∃ n : ℤ, x = 2 * n + 1}
    ¬ ∃ G : Group S, ∀ a b : S,
      (@Mul.mul S G.toMul a b).1 = a.1 * b.1 := by
  dsimp
  intro H
  rcases H with ⟨G, hmul⟩
  let S := {x : ℤ // ∃ n : ℤ, x = 2 * n + 1}
  let e : S := G.toDivInvMonoid.toMonoid.toOne.one
  let a : S := ⟨3, ⟨1, by norm_num⟩⟩
  let b : S := G.toDivInvMonoid.toInv.inv a
  have hleft : e.1 * a.1 = a.1 := by
    calc
      e.1 * a.1 = (@Mul.mul S G.toMul e a).1 := (hmul e a).symm
      _ = a.1 := congrArg Subtype.val (G.toDivInvMonoid.toMonoid.toMulOneClass.one_mul a)
  have he : e.1 = 1 := by
    norm_num [a] at hleft ⊢
    omega
  have hprod : b.1 * a.1 = 1 := by
    calc
      b.1 * a.1 = (@Mul.mul S G.toMul b a).1 := (hmul b a).symm
      _ = e.1 := congrArg Subtype.val (G.inv_mul_cancel a)
      _ = 1 := he
  obtain ⟨n, hn⟩ := b.property
  norm_num [a] at hprod
  omega
