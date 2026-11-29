module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"10 Consecutive Integers contain Coprime Integer\"", "url": "https://proofwiki.org/wiki/10_Consecutive_Integers_contain_Coprime_Integer"}
Model: gpt-6-luna
Run ID: chunk-1124-073322-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-he3opn2m.lean"], "exit": 0}, "proof_sha256": "e01ba12c9a100edc6dc0293ab19233fd58832965a06b5e987272bbb8d7e8e12c", "stored_at": "2026-11-24T13:00:37+00:00"}
-/

public section

/--
Let $n \in \Z$ be an [[Definition:Integer|integer]].
Let $S := \set {n, n + 1, n + 2, \ldots, n + 9}$ be the [[Definition:Set|set]] of $10$ consecutive [[Definition:Integer|integers]] starting from $n$.
Then at least one [[Definition:Element|element]] of $S$ is [[Definition:Coprime Integers|coprime]] to every other [[Definition:Element|element]] of $S$.

Citation: {"source": "ProofWiki, \"10 Consecutive Integers contain Coprime Integer\"", "url": "https://proofwiki.org/wiki/10_Consecutive_Integers_contain_Coprime_Integer", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13393_66fbf21bed : ∀ n : ℤ, ∃ k : Fin 10, ∀ j : Fin 10, j ≠ k → Int.gcd (n + (k.val : ℤ)) (n + (j.val : ℤ)) = 1 := by
  intro n
  let r : ℕ := (n % 210).toNat
  have hr0 : 0 ≤ n % (210 : ℤ) := Int.emod_nonneg _ (by norm_num)
  have hrlt : (n % (210 : ℤ)).toNat < 210 := by
    rw [Int.toNat_lt (Int.emod_nonneg _ (by norm_num))]
    exact Int.emod_lt _ (by norm_num)
  have htab : ∃ k : Fin 10, Nat.Coprime (r + k.val) 210 := by
    have hr : r < 210 := by simpa [r] using hrlt
    interval_cases r <;>
      first
      | exact ⟨0, by decide⟩
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
      | exact ⟨4, by decide⟩
      | exact ⟨5, by decide⟩
      | exact ⟨6, by decide⟩
      | exact ⟨7, by decide⟩
      | exact ⟨8, by decide⟩
      | exact ⟨9, by decide⟩
  obtain ⟨k, hkcop⟩ := htab
  let x : ℤ := n + (k.val : ℤ)
  have hnmod : n % (210 : ℤ) = (r : ℤ) := by
    dsimp [r]
    exact (Int.toNat_of_nonneg hr0).symm
  have hnrep : n = (r : ℤ) + 210 * (n / 210) := by
    rw [← hnmod, Int.emod_def]
    ring
  have hbase : Int.gcd x 210 = 1 := by
    dsimp [x]
    rw [hnrep]
    rw [show (r : ℤ) + 210 * (n / 210) + (k.val : ℤ) =
      ((r : ℤ) + (k.val : ℤ)) + 210 * (n / 210) by ring]
    rw [Int.gcd_add_mul_left_left]
    rw [Int.gcd_def]
    have heq : (r : ℤ) + (k.val : ℤ) = ((r + k.val : ℕ) : ℤ) := by norm_cast
    have habs : Int.natAbs ((r : ℤ) + (k.val : ℤ)) = r + k.val := by
      rw [heq, Int.natAbs_natCast]
    rw [habs]
    simpa [Int.natAbs_natCast, Nat.Coprime] using hkcop
  have hc : Nat.Coprime x.natAbs 210 := by
    simpa [Int.gcd_def, Nat.Coprime] using hbase
  have hcpow : Nat.Coprime x.natAbs (210 ^ 3) := Nat.Coprime.pow_right 3 hc
  have hpow : Int.gcd x ((210 : ℤ) ^ 3) = 1 := by
    rw [Int.gcd_def]
    simpa [Nat.Coprime] using hcpow
  refine ⟨k, ?_⟩
  intro j hj
  let d : ℤ := (j.val : ℤ) - (k.val : ℤ)
  have hdlo : -9 ≤ d := by dsimp [d]; omega
  have hdhi : d ≤ 9 := by dsimp [d]; omega
  have hdne : d ≠ 0 := by
    intro hzero
    apply hj
    apply Fin.ext
    dsimp [d] at hzero
    omega
  have hddvd : d ∣ (210 : ℤ) ^ 3 := by
    interval_cases d <;> norm_num at *
  have hgdivd : (Int.gcd x (n + (j.val : ℤ)) : ℤ) ∣ d := by
    rw [show d = (n + (j.val : ℤ)) - (n + (k.val : ℤ)) by dsimp [d]; ring]
    apply Int.dvd_sub
    · exact Int.gcd_dvd_right _ _
    · exact Int.gcd_dvd_left _ _
  have hgdivpow : (Int.gcd x (n + (j.val : ℤ)) : ℤ) ∣ (210 : ℤ) ^ 3 := hgdivd.trans hddvd
  have hgt : Int.gcd x (n + (j.val : ℤ)) ∣ Int.gcd x ((210 : ℤ) ^ 3) :=
    Nat.dvd_gcd (Int.natCast_dvd.mp (Int.gcd_dvd_left _ _))
      (by simpa using Int.natCast_dvd.mp hgdivpow)
  rw [hpow] at hgt
  have hgEq : Int.gcd x (n + (j.val : ℤ)) = 1 := Nat.dvd_one.mp hgt
  simpa [x] using hgEq
