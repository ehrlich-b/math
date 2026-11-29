module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Right Operation is Anticommutative\"", "url": "https://proofwiki.org/wiki/Right_Operation_is_Anticommutative"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mov1wipe.lean"], "exit": 0}, "proof_sha256": "fec64f34e63b7697b5fb1f05d43d99ea3f2715139be8e56e7962a886434cb339", "stored_at": "2026-11-24T12:00:44+00:00"}
-/

public section

/--
The [[Definition:Right Operation|right operation]] is [[Definition:Anticommutative|anticommutative]]:
:$\forall x, y: x \rightarrow y = y \rightarrow x \iff x = y$

Citation: {"source": "ProofWiki, \"Right Operation is Anticommutative\"", "url": "https://proofwiki.org/wiki/Right_Operation_is_Anticommutative", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_309_2b2a21fb09 : ∀ x y : Prop, (x → y) = (y → x) ↔ x = y := by
  classical
  intro x y
  constructor
  · intro h
    by_cases hx : x
    · by_cases hy : y
      · exact propext ⟨fun _ => hy, fun _ => hx⟩
      · exfalso
        have hxy : x → y := Eq.mp h.symm (fun _ => hx)
        exact hy (hxy hx)
    · by_cases hy : y
      · exfalso
        have hyx : y → x := Eq.mp h (fun _ => hy)
        exact hx (hyx hy)
      · exact propext ⟨fun hxx => (hx hxx).elim, fun hyy => (hy hyy).elim⟩
  · intro hxy
    subst y
    rfl
