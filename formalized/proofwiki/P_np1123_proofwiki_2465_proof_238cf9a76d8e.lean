module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Integer Multiples Closed under Addition\"", "url": "https://proofwiki.org/wiki/Integer_Multiples_Closed_under_Addition"}
Model: gpt-6-luna
Run ID: chunk-1124-061931-forge2
Checker receipt: {"axioms": ["propext"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-pjxcjdpv.lean"], "exit": 0}, "proof_sha256": "238cf9a76d8e7666731c8e1b6c6bf48e69b0be2d9725c230329043d556633de8", "stored_at": "2026-11-24T12:00:43+00:00"}
-/

public section

/--
Let $n \Z$ be the [[Definition:Set of Integer Multiples|set of integer multiples]] of $n$.
Then the [[Definition:Algebraic Structure|algebraic structure]] $\struct {n \Z, +}$ is [[Definition:Closed Algebraic Structure|closed]] under [[Definition:Integer Addition|addition]].

Citation: {"source": "ProofWiki, \"Integer Multiples Closed under Addition\"", "url": "https://proofwiki.org/wiki/Integer_Multiples_Closed_under_Addition", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_2465_05a2e94203 : ∀ n a b : ℤ, n ∣ a → n ∣ b → n ∣ a + b := by
  intro n a b ha hb; exact dvd_add ha hb
