module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Lifting The Exponent Lemma for p=2\"", "url": "https://proofwiki.org/wiki/Lifting_The_Exponent_Lemma_for_p=2"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-48f31zrd.lean"], "exit": 0}, "proof_sha256": "4115416d3f0590b93defdf8c3b3f578a0b2458d76061dd247cad078f6dcfd4ad", "stored_at": "2026-11-24T13:00:25+00:00"}
-/

public section

/--
Let $x, y \in \Z$ be [[Definition:Distinct|distinct]] [[Definition:Odd Integer|odd]] [[Definition:Integer|integers]].
Let $n \ge 1$ be a [[Definition:Natural Number|natural number]].
Let:
:$4 \divides x - y$
where $\divides$ denotes [[Definition:Divisor of Integer|divisibility]].
Then
:$\map {\nu_2} {x^n - y^n} = \map {\nu_2} {x - y} + \map {\nu_2} n$
where $\nu_2$ denotes [[Definition:P-adic Valuation|$2$-adic valuation]].

Citation: {"source": "ProofWiki, \"Lifting The Exponent Lemma for p=2\"", "url": "https://proofwiki.org/wiki/Lifting_The_Exponent_Lemma_for_p=2", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13504_504c95c791 : ∀ (x y : ℤ) (n : ℕ), x ≠ y → Odd x → Odd y → 1 ≤ n → (4 : ℤ) ∣ x - y → padicValNat 2 (Int.natAbs (x ^ n - y ^ n)) = padicValNat 2 (Int.natAbs (x - y)) + padicValNat 2 n := by
  intro x y n hne hx hy hn hxy
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hx2 : ¬ (2 : ℤ) ∣ x := by
    intro h
    exact (Int.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr h)
  have hval := Int.two_pow_sub_pow' (x := x) (y := y) n hxy hx2
  have hdiff : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hn0 : n ≠ 0 := by omega
  have hdiffF : FiniteMultiplicity (2 : ℤ) (x - y) :=
    (padicValRat.finite_int_prime_iff).2 hdiff
  have hnF : FiniteMultiplicity (2 : ℤ) (n : ℤ) :=
    (padicValRat.finite_int_prime_iff).2 (Int.natCast_ne_zero.mpr hn0)
  have hdiffTop : emultiplicity (2 : ℤ) (x - y) ≠ ⊤ := by
    rw [hdiffF.emultiplicity_eq_multiplicity]
    simp
  have hnTop : emultiplicity (2 : ℤ) (n : ℤ) ≠ ⊤ := by
    rw [hnF.emultiplicity_eq_multiplicity]
    simp
  have hnEm : emultiplicity (2 : ℤ) (n : ℤ) = emultiplicity 2 n := by
    simpa using (Int.natCast_emultiplicity 2 n)
  have hpEm : emultiplicity 2 (Int.natAbs (x ^ n - y ^ n)) =
      emultiplicity (2 : ℤ) (x ^ n - y ^ n) := by
    simpa using (Int.emultiplicity_natAbs 2 (x ^ n - y ^ n))
  have hdiffEm : emultiplicity 2 (Int.natAbs (x - y)) =
      emultiplicity (2 : ℤ) (x - y) := by
    simpa using (Int.emultiplicity_natAbs 2 (x - y))
  have hvalNat := congrArg ENat.toNat hval
  rw [ENat.toNat_add hdiffTop hnTop, hnEm, ← hpEm, ← hdiffEm] at hvalNat
  simpa only [Nat.padicValNat_def, Nat.toNat_emultiplicity] using hvalNat
