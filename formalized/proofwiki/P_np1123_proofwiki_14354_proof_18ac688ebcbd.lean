module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Completely Irreducible and Subset Admits Infimum Equals Element implies Element Belongs to Subset\"", "url": "https://proofwiki.org/wiki/Completely_Irreducible_and_Subset_Admits_Infimum_Equals_Element_implies_Element_Belongs_to_Subset"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-j9wq2p1c.lean"], "exit": 0}, "proof_sha256": "18ac688ebcbd64af9680243e9a2a82a23130405305316598336ea2af2a6ed0b0", "stored_at": "2026-11-24T13:00:34+00:00"}
-/

public section

/--
Let $L = \left({S, \preceq}\right)$ be an [[Definition:Ordered Set|ordered set]].
Let $x \in S$ such that
:$x$ is [[Definition:Completely Irreducible|completely irreducible]].
Let $X \subseteq S$ such that
:$X$ admits an [[Definition:Infimum of Set|infimum]] and $x = \inf X$
Then $x \in X$

Citation: {"source": "ProofWiki, \"Completely Irreducible and Subset Admits Infimum Equals Element implies Element Belongs to Subset\"", "url": "https://proofwiki.org/wiki/Completely_Irreducible_and_Subset_Admits_Infimum_Equals_Element_implies_Element_Belongs_to_Subset", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14354_a16b66dbaa : ∀ {α : Type _} [PartialOrder α] (x : α) (X : Set α),
  (∀ Y : Set α, IsGLB Y x → x ∈ Y) →
  IsGLB X x →
  x ∈ X := by
  intro α _ x X h
  exact h X
