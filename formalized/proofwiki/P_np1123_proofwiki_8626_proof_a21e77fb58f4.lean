module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Open Real Interval is Regular Open\"", "url": "https://proofwiki.org/wiki/Open_Real_Interval_is_Regular_Open"}
Model: gpt-6-luna
Run ID: chunk-1124-080440-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-2ciz55or.lean"], "exit": 0}, "proof_sha256": "a21e77fb58f4c9a9564fb47df4ce13648093c2132b5fb477db28aeb4f1bfdf20", "stored_at": "2026-11-24T14:00:34+00:00"}
-/

public section

/--
Let $\struct {\R, \tau}$ denote the [[Definition:Real Number Line with Euclidean Topology|real number line with the usual (Euclidean) topology]].
Let $\openint a b$ be an [[Definition:Open Real Interval|open interval]] of $\R$.
Then $\openint a b$ is [[Definition:Regular Open Set|regular open]] in $\struct {\R, \tau_d}$.

Citation: {"source": "ProofWiki, \"Open Real Interval is Regular Open\"", "url": "https://proofwiki.org/wiki/Open_Real_Interval_is_Regular_Open", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_8626_15299487aa : ∀ a b : ℝ, interior (closure (Set.Ioo a b)) = Set.Ioo a b := by
  intro a b
  by_cases hab : a = b <;> simp [hab, closure_Ioo, interior_Icc]
