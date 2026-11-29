module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Every Set in Von Neumann Universe\"", "url": "https://proofwiki.org/wiki/Every_Set_in_Von_Neumann_Universe"}
Model: gpt-6-luna
Run ID: chunk-1124-070753-forge
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-zl6pcx5m.lean"], "exit": 0}, "proof_sha256": "87d5761a8e5e9cb16988534432999808b48d134edee51906c9a3b662a2392e4b", "stored_at": "2026-11-24T13:00:33+00:00"}
-/

public section

/--
Let $S$ be a [[Definition:Small Class|small class]].
Then $S$ is [[Definition:Well-Founded Set|well-founded]].
{{explain|The connection between "well-founded" and "in von Neumann universe".}}

Citation: {"source": "ProofWiki, \"Every Set in Von Neumann Universe\"", "url": "https://proofwiki.org/wiki/Every_Set_in_Von_Neumann_Universe", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_5586_3673a6a830 : ∀ (S : ZFSet), WellFounded (fun x y : {a : ZFSet // a ∈ S} => x.val ∈ y.val) := by
  intro _
  exact WellFounded.onFun ZFSet.mem_wf
