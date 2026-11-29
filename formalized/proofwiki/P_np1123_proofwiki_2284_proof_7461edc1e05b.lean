module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Factoring Mapping into Quotient and Injection\"", "url": "https://proofwiki.org/wiki/Factoring_Mapping_into_Quotient_and_Injection"}
Model: gpt-6-luna
Run ID: chunk-1124-055244-forge
Checker receipt: {"axioms": ["Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-eus59vn4.lean"], "exit": 0}, "proof_sha256": "7461edc1e05bd9b5aaeef7e4933d5e9a7e6585a556bef2a999ef8b96d2f8d63a", "stored_at": "2026-11-24T12:00:35+00:00"}
-/

public section

/--
Let $f: S \to T$ be a [[Definition:Mapping|mapping]].
Then $f$ can be uniquely '''factored into''' a [[Definition:Quotient Mapping|quotient mapping]], followed by an [[Definition:Injection|injection]].
Thus:
:$f = h \circ q_{\RR_f}$
where:
:$q_{\RR_f}: S \to S / \RR_f: \map {q_{\RR_f} } s = \eqclass s {\RR_f}$
:$h: S / \RR_f \to T: \map h {\eqclass s {\RR_f} } = \map f s$
:$\eqclass s {\RR_f}$ denotes the [[Definition:Equivalence Class|equivalence class]] of $s$ with respect to the [[Definition:Equivalence Relation Induced by Mapping|equivalence relation $\RR$ induced]] on $S$ by $f$.
This can be illustrated using a [[Definition:Commutative Diagram|commutative diagram]] as follows:
::$\begin{xy}\xymatrix@L+2mu@+1em{
 S \ar[r]^*{q_{\RR_f} }
     \ar@{-->}[rd]_*{f = h \circ q_{\RR_f} }
&
 S / \RR_f \ar[d]^*{h}
\\ &
 T
}\end{xy}$

Citation: {"source": "ProofWiki, \"Factoring Mapping into Quotient and Injection\"", "url": "https://proofwiki.org/wiki/Factoring_Mapping_into_Quotient_and_Injection", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2284_090b863150 : ∀ {S : Type*} {T : Type*} (f : S → T),
    ∃! h : Quotient (Setoid.ker f) → T,
      Function.Injective h ∧ f = h ∘ Quotient.mk (Setoid.ker f) := by
  intro S T f
  let h : Quotient (Setoid.ker f) → T :=
    Quotient.lift f (by
      intro a b hab
      exact hab)
  refine ⟨h, ?_, ?_⟩
  · constructor
    · intro x y hxy
      refine Quotient.inductionOn₂
        (motive := fun x y => h x = h y → x = y) x y ?_ hxy
      intro a b hab
      apply Quotient.sound
      exact hab
    · funext a
      rfl
  · intro g hg
    funext x
    refine Quotient.inductionOn x ?_
    intro a
    simpa [h] using (congrFun hg.2 a).symm
