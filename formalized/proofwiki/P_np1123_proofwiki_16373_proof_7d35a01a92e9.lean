module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Embedding Ring into Ring Structure Induced by Ring Operations\"", "url": "https://proofwiki.org/wiki/Embedding_Ring_into_Ring_Structure_Induced_by_Ring_Operations"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-nm8znuua.lean"], "exit": 0}, "proof_sha256": "7d35a01a92e970adb1c840ee5a4dc9886eedfa5352df98c96b1627afb84ed744", "stored_at": "2026-11-24T15:01:00+00:00"}
-/

public section

/--
Let $\struct {R, +, \circ}$ be a [[Definition:Ring (Abstract Algebra)|ring]].
Let $S$ be a [[Definition:Non-Empty Set|non-empty set]].
Let $\struct {R^S, +', \circ'}$ be the [[Definition:Ring of Mappings|ring of mappings]], where $+'$ and $\circ'$ are the [[Definition:Pointwise Operation|pointwise operations induced]] on $R^S$ by $+$ and $\circ$.
For each $r \in R$, let $f_r: S \to R$ be the [[Definition:Mapping|mapping]] defined by:
:$\forall s \in S, \map {f_r} s = r$
That is, $f_r$ is the [[Definition:Constant Mapping|constant mapping]] from $S$ to $r$.
Let $\phi: R \to R^S$ be the [[Definition:Mapping|mapping]] from the [[Definition:Ring (Abstract Algebra)|ring]] $R$ to the ring $R^S$ defined by:
:$\forall r \in R: \map \phi r = f_r$
Then:
:$\phi$ is a [[Definition:Ring Monomorphism|ring monomorphism]].

Citation: {"source": "ProofWiki, \"Embedding Ring into Ring Structure Induced by Ring Operations\"", "url": "https://proofwiki.org/wiki/Embedding_Ring_into_Ring_Structure_Induced_by_Ring_Operations", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16373_655544d886 : ∀ (R S : Type*) [Ring R] [Nonempty S], ∃ φ : R →+* (S → R), (∀ r s, φ r s = r) ∧ Function.Injective φ := by
  intro R S _ _
  let φ : R →+* (S → R) :=
    { toFun := fun r _ => r
      map_one' := by funext s; rfl
      map_mul' := by intro a b; funext s; rfl
      map_zero' := by funext s; rfl
      map_add' := by intro a b; funext s; rfl }
  refine ⟨φ, ?_, ?_⟩
  · intro r s
    rfl
  · intro a b h
    have h' := congrArg (fun f : S → R => f (Classical.choice ‹Nonempty S›)) h
    simpa [φ] using h'
