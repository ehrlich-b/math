module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Nonzero natural number is another natural number successor\"", "url": "https://proofwiki.org/wiki/Nonzero_natural_number_is_another_natural_number_successor"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": [], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-bkr3mbiz.lean"], "exit": 0}, "proof_sha256": "e1b98f300303e6b6956535c9b20d11bc529be426e3871604cc478acde535478d", "stored_at": "2026-11-24T14:00:25+00:00"}
-/

public section

/--
Let $\N$ be the [[Definition:Natural Numbers|0-based natural numbers]]:
:$\N = \left\{{0, 1, 2, \ldots}\right\}$
Let $s: \N \to \N: \map s n = n + 1$ be the [[Definition:Successor Function|successor function]].
Then:
:$\forall n \in \N \setminus \set 0 \paren {\exists m \in \N: \map s m = n }$

Citation: {"source": "ProofWiki, \"Nonzero natural number is another natural number successor\"", "url": "https://proofwiki.org/wiki/Nonzero_natural_number_is_another_natural_number_successor", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_18672_f77e101582 : ∀ n : ℕ, n ≠ 0 → ∃ m : ℕ, m + 1 = n := by
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ m => exact ⟨m, rfl⟩
