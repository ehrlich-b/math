module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Universal Property of Quotient Set\"", "url": "https://proofwiki.org/wiki/Universal_Property_of_Quotient_Set"}
Model: gpt-6-luna
Run ID: chunk-1124-090631-forge
Checker receipt: {"axioms": ["Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-60vp5qrg.lean"], "exit": 0}, "proof_sha256": "0ba93a56e4be704705953b31feb261997c6272431103466b610d66d430c0b5a0", "stored_at": "2026-11-24T15:00:55+00:00"}
-/

public section

/--
Let $X$ and $Y$ be [[Definition:Set|sets]].
Let $\sim$ be an [[Definition:Equivalence Relation|equivalence relation]] on $X$.
Let $\pi : X \to X/\sim$ be the [[Definition:Quotient Mapping|quotient mapping]] to the [[Definition:Quotient Set|quotient set]].
Let $f : X \to Y$ be [[Definition:Invariant Mapping Under Equivalence Relation|$\sim$-invariant]].
Then there exists a unique [[Definition:Mapping|mapping]] $\overline f : X/\!\sim \to Y$ such that $f = \overline f \circ \pi$.
:$\xymatrix{
X \ar[d]_\pi \ar[r]^f & Y\\
X/\sim \ar@{.>}[ru]_{\overline f} }$

Citation: {"source": "ProofWiki, \"Universal Property of Quotient Set\"", "url": "https://proofwiki.org/wiki/Universal_Property_of_Quotient_Set", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14437_92543fff0c : ∀ {X Y : Type*} [s : Setoid X] (f : X → Y), (∀ ⦃a b : X⦄, a ≈ b → f a = f b) → ∃! g : Quotient s → Y, f = g ∘ Quotient.mk s := by
  intro X Y s f hf
  refine ⟨Quotient.lift f (fun a b h => hf h), ?_, ?_⟩
  · funext x
    rfl
  · intro g hg
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      simpa using (congrFun hg x).symm
