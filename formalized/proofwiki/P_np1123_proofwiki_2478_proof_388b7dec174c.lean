module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Isomorphism of External Direct Products\"", "url": "https://proofwiki.org/wiki/Isomorphism_of_External_Direct_Products"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-wfizl4aw.lean"], "exit": 0}, "proof_sha256": "388b7dec174c282b1797a83b4c25fa26276052d026c799343ea1744ca55963e5", "stored_at": "2026-11-24T15:01:02+00:00"}
-/

public section

/--
Let:
:$\struct {S_1 \times S_2, \circ}$ be the [[Definition:External Direct Product|external direct product]] of two [[Definition:Algebraic Structure|algebraic structures]] $\struct {S_1, \circ_1}$ and $\struct {S_2, \circ_2}$
:$\struct {T_1 \times T_2, *}$ be the [[Definition:External Direct Product|external direct product]] of two [[Definition:Algebraic Structure|algebraic structures]] $\struct {T_1, *_1}$ and $\struct {T_2, *_2}$
:$\phi_1$ be an [[Definition:Isomorphism (Abstract Algebra)|isomorphism]] from $\struct {S_1, \circ_1}$ onto $\struct {T_1, *_1}$
:$\phi_2$ be an [[Definition:Isomorphism (Abstract Algebra)|isomorphism]] from $\struct {S_2, \circ_2}$ onto $\struct {T_2, *_2}$.
Then the [[Definition:Mapping|mapping]] $\phi_1 \times \phi_2: \struct {S_1 \times S_2, \circ} \to \struct {T_1 \times T_2, *}$ defined as:
:$\map {\paren {\phi_1 \times \phi_2} } {x, y} = \tuple {\map {\phi_1} x, \map {\phi_2} y}$
is an [[Definition:Isomorphism (Abstract Algebra)|isomorphism]] from $\struct {S_1 \times S_2, \circ}$ to $\struct {T_1 \times T_2, *}$.

Citation: {"source": "ProofWiki, \"Isomorphism of External Direct Products\"", "url": "https://proofwiki.org/wiki/Isomorphism_of_External_Direct_Products", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2478_4c7c0c5ccc : ∀ {S1 S2 T1 T2 : Type*} [Mul S1] [Mul S2] [Mul T1] [Mul T2]
    (e1 : S1 ≃* T1) (e2 : S2 ≃* T2),
    ∃ e : (S1 × S2) ≃* (T1 × T2),
      ∀ x y, e (x, y) = (e1 x, e2 y) := by
  intro S1 S2 T1 T2 inst1 inst2 inst3 inst4 e1 e2
  refine ⟨
    { toEquiv := e1.toEquiv.prodCongr e2.toEquiv
      map_mul' := fun _ _ => Prod.ext (map_mul e1 _ _) (map_mul e2 _ _) }, ?_⟩
  intro x y
  rfl
