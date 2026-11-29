module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Euler's Theorem\"", "url": "https://proofwiki.org/wiki/Euler's_Theorem"}
Model: gpt-6-luna
Run ID: chunk-1124-074042-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-4ha5vvx0.lean"], "exit": 0}, "proof_sha256": "1394a4be61f8855834c9bcd92d3ccc130cf0f9ae0d4f081780e0f5dae60d3fed", "stored_at": "2026-11-24T14:00:28+00:00"}
-/

public section

/--
Let $a, m \in \Z$ be [[Definition:Coprime Integers|coprime integers]]: $a \perp m$.
Let $\map \phi m$ be the [[Definition:Euler Phi Function|Euler $\phi$ function]] of $m$.
Then:
:$a^{\map \phi m} \equiv 1 \pmod m$

Citation: {"source": "ProofWiki, \"Euler's Theorem\"", "url": "https://proofwiki.org/wiki/Euler's_Theorem", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_872_b3c896bc17 : ∀ a m : ℤ, IsCoprime a m → Int.ModEq m (a ^ Nat.totient m.natAbs) 1 := by
  intro a m h
  have hcop : Nat.Coprime a.natAbs m.natAbs := by
    rw [Int.isCoprime_iff_gcd_eq_one] at h
    simpa [Int.gcd_def] using h
  have hnat : Int.ModEq (m.natAbs : ℤ) ((a.natAbs : ℤ) ^ Nat.totient m.natAbs) 1 := by
    exact Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient hcop)
  by_cases ha : 0 ≤ a
  · apply Int.modEq_natAbs.mp
    simpa [Int.natCast_natAbs, abs_of_nonneg ha] using hnat
  · by_cases he : Even (Nat.totient m.natAbs)
    · have hp : a ^ Nat.totient m.natAbs = (a.natAbs : ℤ) ^ Nat.totient m.natAbs := by
        have ha' : a = -(a.natAbs : ℤ) := by
          rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge ha)]
          simp
        calc
          a ^ Nat.totient m.natAbs = (-(a.natAbs : ℤ)) ^ Nat.totient m.natAbs :=
            congrArg (fun x : ℤ => x ^ Nat.totient m.natAbs) ha'
          _ = (a.natAbs : ℤ) ^ Nat.totient m.natAbs := he.neg_pow _
      apply Int.modEq_natAbs.mp
      simpa [hp] using hnat
    · have hsmall : m.natAbs ≤ 2 := by
        by_contra hn
        exact he (Nat.totient_even (Nat.lt_of_not_ge hn))
      by_cases hzero : m.natAbs = 0
      · have he0 : Even (Nat.totient m.natAbs) := by
          rw [hzero, Nat.totient_zero]
          exact ⟨0, rfl⟩
        exact (he he0).elim
      · have hcases : m.natAbs = 1 ∨ m.natAbs = 2 := by omega
        rcases hcases with hone | htwo
        · apply Int.modEq_natAbs.mp
          simp [Int.ModEq, hone]
        · have hbase : Int.ModEq (m.natAbs : ℤ) (a.natAbs : ℤ) 1 := by
            simpa [htwo, Nat.totient_two] using hnat
          have hpar : Int.ModEq (m.natAbs : ℤ) a (a.natAbs : ℤ) := by
            simpa [htwo, Int.natCast_natAbs] using (Int.abs_modEq_two (a := a)).symm
          apply Int.modEq_natAbs.mp
          simpa [htwo, Nat.totient_two] using hpar.trans hbase
