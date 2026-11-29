module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Dual of Total Ordering is Total Ordering\"", "url": "https://proofwiki.org/wiki/Dual_of_Total_Ordering_is_Total_Ordering"}
Model: gpt-6-luna
Run ID: chunk-1124-090938-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-yt5ukhlt.lean"], "exit": 0}, "proof_sha256": "cdaf4958f74557d3adff977e4c19d36c4c6b392d659c479fbfbd4472615147f5", "stored_at": "2026-11-24T15:01:03+00:00"}
-/

public section

/--
Let $\preccurlyeq$ be a [[Definition:Total Ordering|total ordering]].
Then its [[Definition:Dual Ordering|dual ordering]] $\succcurlyeq$ is also a [[Definition:Total Ordering|total ordering]].

Citation: {"source": "ProofWiki, \"Dual of Total Ordering is Total Ordering\"", "url": "https://proofwiki.org/wiki/Dual_of_Total_Ordering_is_Total_Ordering", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2480_4408e1c215 : ∀ {α : Type*} (r : α → α → Prop), IsLinearOrder α r → IsLinearOrder α (fun a b => r b a) := by
  intro α r h
  exact {
    refl := h.refl
    trans := fun a b c hab hbc => h.trans c b a hbc hab
    antisymm := fun a b hab hba => (h.antisymm b a hab hba).symm
    total := fun a b => h.total b a
  }
