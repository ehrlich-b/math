module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Principle of Mathematical Induction/One-Based\"", "url": "https://proofwiki.org/wiki/Principle_of_Mathematical_Induction/One-Based"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4wb8ni9w.lean"], "exit": 0}, "proof_sha256": "f5d5463cff8ac063f87537dd059e7b6b41f894f9030ccdc2a776099c526d30ab", "stored_at": "2026-11-24T13:00:26+00:00"}
-/

public section

/--
Let $\map P n$ be a [[Definition:Propositional Function|propositional function]] depending on $n \in \N_{>0}$.
Suppose that:
:$(1): \quad \map P 1$ is [[Definition:True|true]]
:$(2): \quad \forall k \in \N_{>0}: k \ge 1 : \map P k \implies \map P {k + 1}$
Then:
:$\map P n$ is [[Definition:True|true]] for all $n \in \N_{>0}$.

Citation: {"source": "ProofWiki, \"Principle of Mathematical Induction/One-Based\"", "url": "https://proofwiki.org/wiki/Principle_of_Mathematical_Induction/One-Based", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_17291_bf1e292200 : ∀ (P : ℕ → Prop), P 1 → (∀ k : ℕ, 0 < k → k ≥ 1 → P k → P (k + 1)) → ∀ n : ℕ, 0 < n → P n := by
  intro P h1 hstep n hn
  have hP : ∀ m, P (m + 1) := by
    intro m
    induction m with
    | zero => simpa using h1
    | succ m ih =>
        have h := hstep (m + 1) (by omega) (by omega) ih
        simpa [Nat.add_assoc] using h
  have hn' : n = (n - 1) + 1 := by omega
  rw [hn']
  exact hP (n - 1)
