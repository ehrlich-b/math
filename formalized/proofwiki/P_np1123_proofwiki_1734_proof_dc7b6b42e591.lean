module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Halting Problem is Not Algorithmically Decidable\"", "url": "https://proofwiki.org/wiki/Halting_Problem_is_Not_Algorithmically_Decidable"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-li7axzrl.lean"], "exit": 0}, "proof_sha256": "dc7b6b42e591cc3c4ed035602e5a828671c24ecd77125660e7065bb96019debd", "stored_at": "2026-11-24T15:01:01+00:00"}
-/

public section

/--
Let $H: \N^2 \to \N$ be the [[Definition:Function|function]] given by:
:$\map H {m, n} = 1$ if $m$ [[Unique Code for URM Program|codes]] a [[Definition:URM Program|URM program]] which [[Definition:Unlimited Register Machine#Termination|halts]] with [[Definition:Unlimited Register Machine#Input|input]] $n$
:$\map H {m, n} = 0$ otherwise.
Then $H$ is not [[Definition:Recursive Function|recursive]].

Citation: {"source": "ProofWiki, \"Halting Problem is Not Algorithmically Decidable\"", "url": "https://proofwiki.org/wiki/Halting_Problem_is_Not_Algorithmically_Decidable", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1734_22a9e411af : ¬ ∃ f : ℕ → ℕ, Nat.Partrec (fun x => (Part.some (f x) : Part ℕ)) ∧ ∀ c : Nat.Partrec.Code, ∀ n : ℕ, ((∃ k, c.eval n = Part.some k) → f (Nat.pair (Encodable.encode c) n) = 1) ∧ ((¬ ∃ k, c.eval n = Part.some k) → f (Nat.pair (Encodable.encode c) n) = 0) := by
  rintro ⟨f, hf, hs⟩
  have hfC : Computable f :=
    (Partrec.nat_iff).2 hf |>.of_eq_tot fun _ => by simp
  have hcomp : Computable (fun p : Nat.Partrec.Code × ℕ => f (Nat.pair p.2 p.2)) :=
    hfC.comp ((Primrec₂.natPair.comp Primrec.snd Primrec.snd).to_comp)
  let d : Nat.Partrec.Code → ℕ → Part ℕ := fun _ n =>
    (f (Nat.pair n n)).casesOn (Part.some 0) fun _ => Part.none
  have hd : Partrec₂ d := by
    have hunc : Partrec (fun p : Nat.Partrec.Code × ℕ =>
        (f (Nat.pair p.2 p.2)).casesOn (Part.some 0) fun _ => Part.none) :=
      Partrec.nat_casesOn_right hcomp (Computable.const 0)
        (Partrec.const' (α := (Nat.Partrec.Code × ℕ) × ℕ) (Part.none : Part ℕ)).to₂
    exact hunc.to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ hd
  let n : ℕ := Encodable.encode c
  have hn : n = Encodable.encode c := rfl
  have heval : c.eval n = d c n := congrFun hc n
  have hspec := hs c n
  rw [← hn] at hspec
  cases hv : f (Nat.pair n n) with
  | zero =>
    have heval' : c.eval n = Part.some 0 := by simpa [d, hv] using heval
    have hh : ∃ k, c.eval n = Part.some k := ⟨0, heval'⟩
    have h := hspec.1 hh
    simp [hv] at h
  | succ k =>
    have heval' : c.eval n = Part.none := by simpa [d, hv] using heval
    have hh : ¬ ∃ k, c.eval n = Part.some k := by
      rintro ⟨k, hk⟩
      rw [heval'] at hk
      simp at hk
    have h := hspec.2 hh
    simp [hv] at h
