module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Image of Subset is Image of Restriction\"", "url": "https://proofwiki.org/wiki/Image_of_Subset_is_Image_of_Restriction"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-derlmxzw.lean"], "exit": 0}, "proof_sha256": "04e72f0bcbff07892bf88eea56bb92be6a5d8bcd05a89f6f7d722e6c56307330", "stored_at": "2026-11-24T15:01:02+00:00"}
-/

public section

/--
Let $f: S \to T$ be a [[Definition:Mapping|mapping]].
Let $X \subseteq S$.
Let $f {\restriction_X}$ be the [[Definition:Restriction of Mapping|restriction of $f$ to $X$]].
Then:
:$f \sqbrk X = \Img {f {\restriction_X} }$
where $\Img f$ denotes the [[Definition:Image of Mapping|image]] of $f$, defined as:
:$\Img f = \set {t \in T: \exists s \in S: t = \map f s}$

Citation: {"source": "ProofWiki, \"Image of Subset is Image of Restriction\"", "url": "https://proofwiki.org/wiki/Image_of_Subset_is_Image_of_Restriction", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2274_ba63856711 : ∀ {S T : Type*} (f : S → T) (X : Set S), f '' X = Set.range (fun x : X => f x.1) := by
  intro S T f X
  ext y
  simp
