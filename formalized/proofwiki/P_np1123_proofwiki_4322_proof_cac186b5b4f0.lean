module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"K-Connectivity Implies Lesser Connectivity\"", "url": "https://proofwiki.org/wiki/K-Connectivity_Implies_Lesser_Connectivity"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-veajcjq2.lean"], "exit": 0}, "proof_sha256": "cac186b5b4f0d10a649b8b33c2bcf608cde4e475508471ff01bb308612b62039", "stored_at": "2026-11-24T13:00:27+00:00"}
-/

public section

/--
If a [[Definition:Graph|graph]] $G$ is [[Definition:K-Connected|$k$-connected]], then $G$ is $l$-connected for all $l \in \Z : 0 < l < k$.

Citation: {"source": "ProofWiki, \"K-Connectivity Implies Lesser Connectivity\"", "url": "https://proofwiki.org/wiki/K-Connectivity_Implies_Lesser_Connectivity", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_4322_df684d71e7 : ∀ {V : Type*} (G : SimpleGraph V) (k : ℤ),
  (let KConnected : ℤ → Prop := fun n =>
    (n.toNat : ℕ∞) + 1 ≤ ENat.card V ∧
      ∀ u v, ∀ ⦃s : Set V⦄, s.encard < (n.toNat : ℕ∞) →
        (hu : u ∉ s) → (hv : v ∉ s) →
          (G.induce sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩
   KConnected k → ∀ l : ℤ, 0 < l → l < k → KConnected l) := by
  intro V G k
  dsimp only
  intro hk l hl hlk
  have hn : l.toNat ≤ k.toNat := by omega
  have hn' : (l.toNat : ℕ∞) ≤ (k.toNat : ℕ∞) := by exact_mod_cast hn
  constructor
  · exact le_trans (by gcongr) hk.1
  · intro u v s hs hu hv
    exact hk.2 u v (lt_of_lt_of_le hs (by exact_mod_cast hn)) hu hv
