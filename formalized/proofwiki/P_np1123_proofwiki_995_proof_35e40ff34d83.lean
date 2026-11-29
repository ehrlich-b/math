module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Finitely Generated Vector Space has Basis\"", "url": "https://proofwiki.org/wiki/Finitely_Generated_Vector_Space_has_Basis"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-y_c7s_o0.lean"], "exit": 0}, "proof_sha256": "35e40ff34d83c1bd1e454f291454861dae17f479e7906458f058bfeebd7e2937", "stored_at": "2026-11-24T14:00:29+00:00"}
-/

public section

/--
Let $K$ be a [[Definition:Division Ring|division ring]].
Let $V$ be a [[Definition:Finitely Generated Module|finitely generated]] [[Definition:Vector Space|vector space]] over $K$.
Then $V$ has a [[Definition:Finite Set|finite]] [[Definition:Basis of Vector Space|basis]].

Citation: {"source": "ProofWiki, \"Finitely Generated Vector Space has Basis\"", "url": "https://proofwiki.org/wiki/Finitely_Generated_Vector_Space_has_Basis", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_995_2cad9b35b3 : ∀ (K : Type*) [DivisionRing K] (V : Type*) [AddCommGroup V] [Module K V] [Module.Finite K V], ∃ (ι : Type*) (_ : Fintype ι), Nonempty (Module.Basis ι K V) := by
  intro K _ V _ _ hV
  classical
  exact ⟨ULift (Fin (Module.finrank K V)), inferInstance,
    ⟨(Module.finBasis K V).reindex Equiv.ulift.symm⟩⟩
