module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Image of Canonical Injection is Kernel of Projection\"", "url": "https://proofwiki.org/wiki/Image_of_Canonical_Injection_is_Kernel_of_Projection"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-at0d3ugl.lean"], "exit": 0}, "proof_sha256": "e5d5cdea4f1a8883eacfa6b8f8791e6f8fea883b72fa391722840fbabd4b408f", "stored_at": "2026-11-24T12:00:44+00:00"}
-/

public section

/--
Let $\struct {G_1, \circ_1}$ and $\struct {G_2, \circ_2}$ be [[Definition:Group|groups]] with [[Definition:Identity Element|identity elements]] $e_1$ and $e_2$ respectively.
Let $\struct {G_1 \times G_2, \circ}$ be the [[Definition:Group Direct Product|group direct product]] of $\struct {G_1, \circ_1}$ and $\struct {G_2, \circ_2}$
Let:
:$\pr_1: \struct {G_1 \times G_2, \circ} \to \struct {G_1, \circ_1}$ be the [[Definition:First Projection|first projection]] from $\struct {G_1 \times G_2, \circ}$ to $\struct {G_1, \circ_1}$
:$\pr_2: \struct {G_1 \times G_2, \circ} \to \struct {G_2, \circ_2}$ be the [[Definition:Second Projection|second projection]] from $\struct {G_1 \times G_2, \circ}$ to $\struct {G_2, \circ_2}$.
Let:
:$\inj_1: \struct {G_1, \circ_1} \to \struct {G_1 \times G_2, \circ}$ be the [[Definition:Canonical Injection (Abstract Algebra)|canonical injection]] from $\struct {G_1, \circ_1}$ to $\struct {G_1 \times G_2, \circ}$
:$\inj_2: \struct {G_2, \circ_2} \to \struct {G_1 \times G_2, \circ}$ be the [[Definition:Canonical Injection (Abstract Algebra)|canonical injection]] from $\struct {G_2, \circ_2}$ to $\struct {G_1 \times G_2, \circ}$.
Then:
:$(1): \quad \Img {\inj_1} = \map \ker {\pr_2}$
:$(2): \quad \Img {\inj_2} = \map \ker {\pr_1}$
That is:
:the [[Definition:Image of Mapping|image]] of the [[Definition:Canonical Injection (Abstract Algebra)|(first) canonical injection]] is the [[Definition:Kernel of Group Homomorphism|kernel]] of the [[Definition:Second Projection|second projection]]
:the [[Definition:Image of Mapping|image]] of the [[Definition:Canonical Injection (Abstract Algebra)|(second) canonical injection]] is the [[Definition:Kernel of Group Homomorphism|kernel]] of the [[Definition:First Projection|first projection]].

Citation: {"source": "ProofWiki, \"Image of Canonical Injection is Kernel of Projection\"", "url": "https://proofwiki.org/wiki/Image_of_Canonical_Injection_is_Kernel_of_Projection", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5827_9d548ac9b1 : ∀ (G₁ G₂ : Type*) [Group G₁] [Group G₂],
    Set.range (fun x : G₁ => (x, (1 : G₂))) = {p : G₁ × G₂ | p.2 = 1} ∧
    Set.range (fun y : G₂ => ((1 : G₁), y)) = {p : G₁ × G₂ | p.1 = 1} := by
  intro G₁ G₂ _ _
  constructor <;> ext ⟨a, b⟩ <;> simp [eq_comm]
