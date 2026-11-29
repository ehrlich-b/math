module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Product with Repdigit can be Split into Parts which Add to Repdigit\"", "url": "https://proofwiki.org/wiki/Product_with_Repdigit_can_be_Split_into_Parts_which_Add_to_Repdigit"}
Model: gpt-6-luna
Run ID: chunk-1124-092931-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-3n998q1e.lean"], "exit": 0}, "proof_sha256": "5dc13caa7c1152dcef21cac2bb96670d33cf1ad6c6542911e4c1d27fca444696", "stored_at": "2026-11-24T15:01:18+00:00"}
-/

public section

/--
Let $n$ be a [[Definition:Positive Integer|positive integer]] with $d_1$ [[Definition:Digit|digits]].
Let $m$ be a [[Definition:Repdigit Number|repdigit number]] with $d_2$ [[Definition:Digit|digits]] such that $d_2 > d_1$.
Let $r$ consist of the result when the rightmost $d_2$ [[Definition:Digit|digits]] of $m n$ is cut off and added to the remaining left hand portion.
Then $r$ is a [[Definition:Repdigit Number|repdigit number]].

Citation: {"source": "ProofWiki, \"Product with Repdigit can be Split into Parts which Add to Repdigit\"", "url": "https://proofwiki.org/wiki/Product_with_Repdigit_can_be_Split_into_Parts_which_Add_to_Repdigit", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_14674_758369cf26 : ∀ (n m r d1 d2 : ℕ), 0 < n → 0 < d1 → 10 ^ (d1 - 1) ≤ n → n < 10 ^ d1 → (∃ digit : ℕ, 0 < digit ∧ digit < 10 ∧ m = digit * (∑ i ∈ Finset.range d2, 10 ^ i)) → 10 ^ (d2 - 1) ≤ m → m < 10 ^ d2 → d1 < d2 → r = m * n / 10 ^ d2 + m * n % 10 ^ d2 → ∃ digits digit : ℕ, 0 < digits ∧ 0 < digit ∧ digit < 10 ∧ r = digit * (∑ i ∈ Finset.range digits, 10 ^ i) := by
  intro n m r d1 d2 hn hd1 hlow hhigh hm hmlow hmhigh horder hr
  rcases hm with ⟨digit, hdigitpos, hdigitlt, hmrep⟩
  let S : ℕ := ∑ i ∈ Finset.range d2, 10 ^ i
  let B : ℕ := 10 ^ d2
  let a : ℕ := digit * n
  let q : ℕ := a / 9
  let s : ℕ := a % 9
  let x : ℕ := m * n
  have geom (k : ℕ) : 9 * (∑ i ∈ Finset.range k, 10 ^ i) + 1 = 10 ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [ih]
  have hd2pos : 0 < d2 := by omega
  have hBgt : 1 < B := by
    dsimp [B]
    exact Nat.one_lt_pow (Nat.ne_of_gt hd2pos) (by norm_num)
  have hgeom : 9 * S + 1 = B := by simpa [S, B] using geom d2
  have hSpos : 0 < S := by omega
  have hpow : 10 * 10 ^ d1 ≤ B := by
    change 10 * 10 ^ d1 ≤ 10 ^ d2
    calc
      10 * 10 ^ d1 = 10 ^ (d1 + 1) := by rw [pow_succ]; ring
      _ ≤ 10 ^ d2 := pow_le_pow_right₀ (by norm_num) (by omega)
  have ha_pos : 0 < a := by
    dsimp [a]
    exact Nat.mul_pos hdigitpos hn
  have ha_lt : a < B := by
    dsimp [a]
    calc
      digit * n < 10 * n := Nat.mul_lt_mul_of_pos_right hdigitlt hn
      _ < 10 * 10 ^ d1 := Nat.mul_lt_mul_of_pos_left hhigh (by norm_num)
      _ ≤ B := hpow
  have hdiv : 9 * q + s = a := by
    dsimp [q, s]
    have h := Nat.mod_add_div a 9
    omega
  have hx : x = a * S := by
    dsimp [x, a, S]
    rw [hmrep]
    ring
  have hxsum : x + q = q * B + s * S := by
    calc
      x + q = a * S + q := by rw [hx]
      _ = q * (9 * S + 1) + s * S := by rw [← hdiv]; ring
      _ = q * B + s * S := by rw [← hgeom]
  by_cases hs0 : s = 0
  · have hqpos : 0 < q := by omega
    have hqleA : q ≤ a := by omega
    have hqleB : q ≤ B := by omega
    have hqsub : q = q - 1 + 1 := by omega
    have hprod : q * B = (q - 1) * B + B := by
      calc
        q * B = (q - 1 + 1) * B := congrArg (fun t : ℕ => t * B) hqsub
        _ = (q - 1) * B + B := by ring
    have hxsum0 : x + q = q * B := by simpa [hs0] using hxsum
    have hxdec : x = (q - 1) * B + (B - q) := by omega
    have htlt : B - q < B := by omega
    have hqdiv : x / B = q - 1 := by
      rw [hxdec, Nat.mul_comm (q - 1) B, Nat.add_comm (B * (q - 1)) (B - q),
        Nat.add_mul_div_left, Nat.div_eq_of_lt htlt]
      simp
      omega
    have hqmod : x % B = B - q := by
      rw [hxdec, Nat.mul_comm (q - 1) B, Nat.add_comm (B * (q - 1)) (B - q),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htlt]
    have hrout : r = 9 * S := by
      calc
        r = (q - 1) + (B - q) := by rw [hr, hqdiv, hqmod]
        _ = B - 1 := by omega
        _ = 9 * S := by omega
    refine ⟨d2, 9, hd2pos, by norm_num, by norm_num, ?_⟩
    simpa [S] using hrout
  · have hspos : 0 < s := by omega
    have hslt : s < 9 := by
      dsimp [s]
      exact Nat.mod_lt a (by norm_num)
    have hqleS : q ≤ S := by omega
    have hsone : 1 ≤ s := by omega
    have hSle : S ≤ s * S := by
      calc
        S = 1 * S := by simp
        _ ≤ s * S := Nat.mul_le_mul_right S hsone
    have hqleprod : q ≤ s * S := hqleS.trans hSle
    have hs8 : s ≤ 8 := by omega
    have hsSmul : s * S ≤ 8 * S := Nat.mul_le_mul_right S hs8
    have hsSlt : s * S < B := by
      rw [← hgeom]
      nlinarith [hSpos, hsSmul]
    have htlt : s * S - q < B := by omega
    have hxdec : x = q * B + (s * S - q) := by omega
    have hqdiv : x / B = q := by
      rw [hxdec, Nat.mul_comm q B, Nat.add_comm (B * q) (s * S - q),
        Nat.add_mul_div_left, Nat.div_eq_of_lt htlt]
      simp
      omega
    have hqmod : x % B = s * S - q := by
      rw [hxdec, Nat.mul_comm q B, Nat.add_comm (B * q) (s * S - q),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htlt]
    have hrout : r = s * S := by
      calc
        r = q + (s * S - q) := by rw [hr, hqdiv, hqmod]
        _ = s * S := Nat.add_sub_of_le hqleprod
    refine ⟨d2, s, hd2pos, hspos, ?_, ?_⟩
    · omega
    · simpa [S] using hrout
