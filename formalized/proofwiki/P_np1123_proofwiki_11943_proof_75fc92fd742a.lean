module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Upper Closure of Singleton\"", "url": "https://proofwiki.org/wiki/Upper_Closure_of_Singleton"}
Model: gpt-6-luna
Run ID: chunk-1124-071705-forge2
Checker receipt: {"axioms": ["propext", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-wim067jo.lean"], "exit": 0}, "proof_sha256": "75fc92fd742a0354f6d4be015344a0a45bcc38f92798ecb47e834da5fee01e80", "stored_at": "2026-11-24T13:00:33+00:00"}
-/

public section

/--
Let $\left({S, \preceq}\right)$ be an [[Definition:Ordered Set|ordered set]].
Let $s$ be an [[Definition:Element|element]] of $S$.
Then:
:$\left\{ {s}\right\}^\succeq = s^\succeq$
where:
:$\left\{ {s}\right\}^\succeq$ denotes the [[Definition:Upper Closure/Set|upper closure]] of $\left\{ {s}\right\}$
:$s^\succeq$ denotes the [[Definition:Upper Closure/Element|upper closure]] of $s$

Citation: {"source": "ProofWiki, \"Upper Closure of Singleton\"", "url": "https://proofwiki.org/wiki/Upper_Closure_of_Singleton", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_11943_f79a5b0207 : ∀ {S : Type*} [PartialOrder S] (s : S), {x | ∃ y ∈ ({s} : Set S), y ≤ x} = Set.Ici s := by
  intro S _ s
  ext x
  simp
