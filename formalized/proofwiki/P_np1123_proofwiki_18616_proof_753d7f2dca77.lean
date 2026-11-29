module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Existence and Uniqueness of Image of Relation\"", "url": "https://proofwiki.org/wiki/Existence_and_Uniqueness_of_Image_of_Relation"}
Model: gpt-6-luna
Run ID: chunk-1124-082513-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-j4641glc.lean"], "exit": 0}, "proof_sha256": "753d7f2dca77e2c78ba9686cd64f3305af6adf684c7062b58045899a56f39f97", "stored_at": "2026-11-24T14:00:35+00:00"}
-/

public section

/--
Let $V$ be a [[Definition:Basic Universe|basic universe]].
Let $\RR \subseteq V \times V$ be a [[Definition:Relation (Class Theory)|relation]].
Then the [[Definition:Image of Relation|image]] $\Img \RR$ of $\RR$ exists and is unique.

Citation: {"source": "ProofWiki, \"Existence and Uniqueness of Image of Relation\"", "url": "https://proofwiki.org/wiki/Existence_and_Uniqueness_of_Image_of_Relation", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18616_730c22e1d8 : ∀ (V : Type*) (RR : Set (V × V)), ∃! I : Set V, ∀ y, y ∈ I ↔ ∃ x, (x, y) ∈ RR := by
  intro V RR
  refine ⟨{y | ∃ x, (x, y) ∈ RR}, ?_, ?_⟩
  · intro y; rfl
  · intro I hI; ext y; exact hI y
