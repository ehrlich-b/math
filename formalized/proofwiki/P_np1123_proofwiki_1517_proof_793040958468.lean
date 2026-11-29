module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Induced Structure Inverse\"", "url": "https://proofwiki.org/wiki/Induced_Structure_Inverse"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-naz010p5.lean"], "exit": 0}, "proof_sha256": "793040958468ff3be6fa69e459c60803baf06179ead8d76f3f2a5c7b716571d0", "stored_at": "2026-11-24T13:00:34+00:00"}
-/

public section

/--
Let $\struct {G, \oplus}$ be a [[Definition:Group|group]] whose [[Definition:Identity Element|identity]] is $e_G$.
Let $S$ be a [[Definition:Set|set]].
Let $\struct {G^S, \oplus}$ be the structure on $G^S$ [[Definition:Induced Structure|induced]] by $\oplus$.
Let $f \in G^S$.
Let $f^* \in G^S$ be defined as follows:
:$\forall f \in G^S: \forall x \in S: \map {f^*} x = \paren {\map f x}^{-1}$
Then $f^*$ is the [[Definition:Inverse Element|inverse]] of $f$ for the [[Definition:Pointwise Operation|pointwise operation induced]] on $G^S$ by $\oplus$.

Citation: {"source": "ProofWiki, \"Induced Structure Inverse\"", "url": "https://proofwiki.org/wiki/Induced_Structure_Inverse", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_1517_cb62323e91 : ∀ {G S : Type*} [Group G] (f : S → G), (fun x => (f x)⁻¹) = f⁻¹ := by
  intro G S inst f
  rfl
