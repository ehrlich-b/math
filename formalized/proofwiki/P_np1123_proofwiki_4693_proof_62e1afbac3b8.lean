module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Duals of Isomorphic Ordered Sets are Isomorphic\"", "url": "https://proofwiki.org/wiki/Duals_of_Isomorphic_Ordered_Sets_are_Isomorphic"}
Model: gpt-6-luna
Run ID: chunk-1124-104730-forge
Checker receipt: {"axioms": ["Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-klqgmprr.lean"], "exit": 0}, "proof_sha256": "62e1afbac3b8da1f0a93eaab5f22a95a29f8303fc2a1e42c1d3272541d3aedb8", "stored_at": "2026-11-24T16:01:13+00:00"}
-/

public section

/--
Let $\struct {S, \preccurlyeq_1}$ and $\struct {T, \preccurlyeq_2}$ be [[Definition:Ordered Set|ordered sets]].
Let $\struct {S, \succcurlyeq_1}$ and $\struct {T, \succcurlyeq_2}$ be the [[Definition:Dual Ordered Set|dual ordered sets]] of $\struct {S, \preccurlyeq_1}$ and $\struct {T, \preccurlyeq_2}$ respectively.
Let $f: \struct {S, \preccurlyeq_1} \to \struct {T, \preccurlyeq_2}$ be an [[Definition:Order Isomorphism|order isomorphism]].
Then $f: \struct {S, \succcurlyeq_1} \to {T, \succcurlyeq_2} $ is also an [[Definition:Order Isomorphism|order isomorphism]].

Citation: {"source": "ProofWiki, \"Duals of Isomorphic Ordered Sets are Isomorphic\"", "url": "https://proofwiki.org/wiki/Duals_of_Isomorphic_Ordered_Sets_are_Isomorphic", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4693_0bcff1b61a : ∀ {S T : Type*} [PartialOrder S] [PartialOrder T] (f : S ≃o T), ∃ g : Sᵒᵈ ≃o Tᵒᵈ, ∀ x : S, g x = f x := by
  intro S T _ _ f
  exact ⟨OrderIso.dual f, fun _ => rfl⟩
