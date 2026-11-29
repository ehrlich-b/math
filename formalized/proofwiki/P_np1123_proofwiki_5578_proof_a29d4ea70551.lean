module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Trivial Group is Terminal Object of Category of Groups\"", "url": "https://proofwiki.org/wiki/Trivial_Group_is_Terminal_Object_of_Category_of_Groups"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-c1qevpvi.lean"], "exit": 0}, "proof_sha256": "a29d4ea70551a66d35029a57ec12860b657783c52f146449473a2b23680fe2b4", "stored_at": "2026-11-24T14:00:26+00:00"}
-/

public section

/--
Let $\mathbf{Grp}$ be the [[Definition:Category of Groups|category of groups]].
Let $\left\{{e}\right\}$ be the [[Definition:Trivial Group|trivial group]].
Then $\left\{{e}\right\}$ is a [[Definition:Terminal Object|terminal object]] of $\mathbf{Grp}$.

Citation: {"source": "ProofWiki, \"Trivial Group is Terminal Object of Category of Groups\"", "url": "https://proofwiki.org/wiki/Trivial_Group_is_Terminal_Object_of_Category_of_Groups", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5578_1b72b8d3d2 : Nonempty (CategoryTheory.Limits.IsTerminal (GrpCat.of PUnit)) := by
  refine ⟨CategoryTheory.Limits.IsTerminal.ofUniqueHom
    (fun X => (1 : X ⟶ GrpCat.of PUnit)) fun X f => ?_⟩
  ext x
