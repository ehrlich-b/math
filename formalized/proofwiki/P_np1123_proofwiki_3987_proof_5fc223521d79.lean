module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Powers of Commuting Elements of Semigroup Commute\"", "url": "https://proofwiki.org/wiki/Powers_of_Commuting_Elements_of_Semigroup_Commute"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ai7eeeje.lean"], "exit": 0}, "proof_sha256": "5fc223521d7983132f9bede0ae91526b8f971d6b20e9dfd8b63be56482b99792", "stored_at": "2026-11-24T15:01:06+00:00"}
-/

public section

/--
:$\forall m, n \in \N_{>0}: \paren {\circ^m a} \circ \paren {\circ^n b} = \paren {\circ^n b} \circ \paren {\circ^m a}$

Citation: {"source": "ProofWiki, \"Powers of Commuting Elements of Semigroup Commute\"", "url": "https://proofwiki.org/wiki/Powers_of_Commuting_Elements_of_Semigroup_Commute", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3987_81c73bc83d : ∀ {α : Type*} [Semigroup α] (a b : α), a * b = b * a → ∀ m n : ℕ, 0 < m → 0 < n → List.foldl (· * ·) a (List.replicate (m - 1) a) * List.foldl (· * ·) b (List.replicate (n - 1) b) = List.foldl (· * ·) b (List.replicate (n - 1) b) * List.foldl (· * ·) a (List.replicate (m - 1) a) := by
  intro α _ a b hab m n _ _
  let A : ℕ → α := fun k => List.foldl (· * ·) a (List.replicate k a)
  let B : ℕ → α := fun k => List.foldl (· * ·) b (List.replicate k b)
  have hrecA (k : ℕ) : A (k + 1) = A k * a := by
    simp [A, List.replicate_succ', List.foldl_append]
  have hrecB (k : ℕ) : B (k + 1) = B k * b := by
    simp [B, List.replicate_succ', List.foldl_append]
  have hA : ∀ k, A k * b = b * A k := by
    intro k
    induction k with
    | zero => simpa [A] using hab
    | succ k ih =>
      rw [hrecA]
      calc
        (A k * a) * b = A k * (a * b) := by rw [mul_assoc]
        _ = A k * (b * a) := by rw [hab]
        _ = (A k * b) * a := by rw [← mul_assoc]
        _ = (b * A k) * a := by rw [ih]
        _ = b * (A k * a) := by rw [mul_assoc]
  have hAB : ∀ k l, A k * B l = B l * A k := by
    intro k l
    induction l with
    | zero => simpa [B] using hA k
    | succ l ih =>
      rw [hrecB]
      calc
        A k * (B l * b) = (A k * B l) * b := by rw [← mul_assoc]
        _ = (B l * A k) * b := by rw [ih]
        _ = B l * (A k * b) := by rw [mul_assoc]
        _ = B l * (b * A k) := by rw [hA k]
        _ = (B l * b) * A k := by rw [← mul_assoc]
  simpa [A, B] using hAB (m - 1) (n - 1)
