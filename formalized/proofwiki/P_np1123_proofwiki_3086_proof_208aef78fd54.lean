module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Odd-Even Topology is Weakly Countably Compact\"", "url": "https://proofwiki.org/wiki/Odd-Even_Topology_is_Weakly_Countably_Compact"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-xi71dyiz.lean"], "exit": 0}, "proof_sha256": "208aef78fd54c91e96c364b28c5bdefed941d3be139b7a78153d1fed80302b94", "stored_at": "2026-11-24T13:00:40+00:00"}
-/

public section

/--
Let $T = \struct {\Z_{>0}, \tau}$ be a [[Definition:Topological Space|topological space]] where $\tau$ is the [[Definition:Odd-Even Topology|odd-even topology]] on the [[Definition:Strictly Positive Integer|strictly positive integers]] $\Z_{>0}$.
Then $T$ is [[Definition:Weakly Countably Compact Space|weakly countably compact]].

Citation: {"source": "ProofWiki, \"Odd-Even Topology is Weakly Countably Compact\"", "url": "https://proofwiki.org/wiki/Odd-Even_Topology_is_Weakly_Countably_Compact", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_3086_487af40af5 : ∀ (τ : TopologicalSpace ℕ+), (∀ U : Set ℕ+, @IsOpen ℕ+ τ U ↔ U = ∅ ∨ ∀ n : ℕ+, _root_.Odd (n : ℕ) → n ∈ U) → ∀ U : ℕ → Set ℕ+, (∀ k, @IsOpen ℕ+ τ (U k)) → (⋃ k, U k) = Set.univ → ∃ N : ℕ, ∀ V : Set ℕ+, @IsOpen ℕ+ τ V → V ≠ ∅ → ∃ x : ℕ+, x ∈ V ∧ ∃ k ≤ N, x ∈ U k := by
  intro τ hτ U hU hcover
  let x : ℕ+ := ⟨1, by norm_num⟩
  have hxodd : Odd (x : ℕ) := by
    change Odd 1
    exact ⟨0, by norm_num⟩
  have hxcover : x ∈ ⋃ k, U k := by
    rw [hcover]
    exact Set.mem_univ x
  rcases Set.mem_iUnion.mp hxcover with ⟨k, hxk⟩
  refine ⟨k, ?_⟩
  intro V hVopen hVne
  have hVall : ∀ n : ℕ+, Odd (n : ℕ) → n ∈ V := by
    rcases (hτ V).mp hVopen with h | h
    · exact False.elim (hVne h)
    · exact h
  have hUall : ∀ n : ℕ+, Odd (n : ℕ) → n ∈ U k := by
    rcases (hτ (U k)).mp (hU k) with h | h
    · simp [h] at hxk
    · exact h
  exact ⟨x, hVall x hxodd, k, le_rfl, hUall x hxodd⟩
