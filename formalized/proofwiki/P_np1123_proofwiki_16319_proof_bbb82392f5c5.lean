module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Residue Classes form Partition of Integers\"", "url": "https://proofwiki.org/wiki/Residue_Classes_form_Partition_of_Integers"}
Model: gpt-6-luna
Run ID: chunk-1124-083246-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-mess8ics.lean"], "exit": 0}, "proof_sha256": "bbb82392f5c512efd1549f88f13f85037043c76984e390c67d891e5bbf3c1494", "stored_at": "2026-11-24T14:00:37+00:00"}
-/

public section

/--
Let $m \in \Z_{>0}$ be a [[Definition:Strictly Positive Integer|(strictly) positive integer]].
Let $\Z_m$ be the [[Definition:Set of Residue Classes|set of residue classes modulo $m$]]:
:$\Z_m = \set {\eqclass 0 m, \eqclass 1 m, \dotsc, \eqclass {m - 1} m}$
Then $\Z_m$ forms a [[Definition:Set Partition|partition]] of $\Z$.

Citation: {"source": "ProofWiki, \"Residue Classes form Partition of Integers\"", "url": "https://proofwiki.org/wiki/Residue_Classes_form_Partition_of_Integers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_16319_4bdd0348ec : ∀ (m : ℕ), 0 < m →
    (∀ z : ℤ, ∃ i : Fin m, z % (m : ℤ) = (i.val : ℤ)) ∧
    (∀ i j : Fin m, i ≠ j → ∀ z : ℤ,
      z % (m : ℤ) = (i.val : ℤ) → z % (m : ℤ) = (j.val : ℤ) → False) ∧
    (∀ i : Fin m, ∃ z : ℤ, z % (m : ℤ) = (i.val : ℤ)) := by
  intro m hm
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  constructor
  · intro z
    have hnonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
    have hlt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
    refine ⟨⟨(z % (m : ℤ)).toNat, ?_⟩, ?_⟩
    · exact (Int.toNat_lt_of_ne_zero (by omega : m ≠ 0)).2 hlt
    · exact (Int.toNat_of_nonneg hnonneg).symm
  constructor
  · intro i j hij z hi hj
    apply hij
    apply Fin.ext
    exact_mod_cast hi.symm.trans hj
  · intro i
    refine ⟨(i.val : ℤ), ?_⟩
    apply Int.emod_eq_of_lt
    · exact_mod_cast (Nat.zero_le i.val)
    · exact_mod_cast i.isLt
