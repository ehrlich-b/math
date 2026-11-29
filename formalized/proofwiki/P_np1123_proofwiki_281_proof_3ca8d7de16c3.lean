module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Trivial Ordering is Universally Compatible\"", "url": "https://proofwiki.org/wiki/Trivial_Ordering_is_Universally_Compatible"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": ["Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-ctmiqigt.lean"], "exit": 0}, "proof_sha256": "3ca8d7de16c3049f171100ab8f03eb8734d2e422fa6c1abe62ad7c7b150e4e73", "stored_at": "2026-11-24T15:01:04+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Set|set]].
Let $\RR$ be the [[Definition:Trivial Ordering|trivial ordering]] on $S$.
Then $\RR$ is [[Definition:Universally Compatible Relation|universally compatible]].

Citation: {"source": "ProofWiki, \"Trivial Ordering is Universally Compatible\"", "url": "https://proofwiki.org/wiki/Trivial_Ordering_is_Universally_Compatible", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_281_0cf75f439f : ∀ (S : Type),
    let RR : S → S → Prop := Eq
    ∀ {n : ℕ} (f : (Fin n → S) → S) (x y : Fin n → S),
      (∀ i, RR (x i) (y i)) → RR (f x) (f y) := by
  intro S
  dsimp
  intro n f x y h
  have : x = y := funext h
  subst y
  rfl
