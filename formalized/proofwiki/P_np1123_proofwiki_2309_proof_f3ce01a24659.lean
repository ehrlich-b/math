module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence of Disjunctive Normal Form of Statement\"", "url": "https://proofwiki.org/wiki/Existence_of_Disjunctive_Normal_Form_of_Statement"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-tkwdg24p.lean"], "exit": 0}, "proof_sha256": "f3ce01a2465917070a175b0de4ff843e66d9f9725ec0001e18da148d3513a1a3", "stored_at": "2026-11-24T12:00:40+00:00"}
-/

public section

/--
Any [[Definition:Propositional Formula|propositional formula]] can be expressed in [[Definition:Disjunctive Normal Form|disjunctive normal form (DNF)]].

Citation: {"source": "ProofWiki, \"Existence of Disjunctive Normal Form of Statement\"", "url": "https://proofwiki.org/wiki/Existence_of_Disjunctive_Normal_Form_of_Statement", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2309_f47fb43a7a : ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool, ∃ clauses : List (List (Fin n × Bool)), ∀ v : Fin n → Bool, f v = clauses.any (fun clause => clause.all (fun lit => v lit.1 == lit.2)) := by
  intro n f
  classical
  let assignments : List (Fin n → Bool) := Finset.univ.toList
  let clause (w : Fin n → Bool) : List (Fin n × Bool) :=
    List.ofFn (fun i : Fin n => (i, w i))
  let clauses : List (List (Fin n × Bool)) :=
    (assignments.filter f).map clause
  refine ⟨clauses, ?_⟩
  intro v
  cases hfv : f v <;>
    simp [clauses, assignments, clause]
  · intro x hx
    by_contra hn
    have hpoint : ∀ i, v i = x i := by
      intro i
      by_contra hne
      exact hn ⟨i, hne⟩
    have hvx : v = x := funext hpoint
    subst x
    simp [hfv] at hx
  · exact ⟨v, hfv, fun a => rfl⟩
