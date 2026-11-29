module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Denominators of Simple Continued Fraction are Strictly Positive\"", "url": "https://proofwiki.org/wiki/Denominators_of_Simple_Continued_Fraction_are_Strictly_Positive"}
Model: gpt-6-luna
Run ID: chunk-1124-060809-forge
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-35k3clpp.lean"], "exit": 0}, "proof_sha256": "cc6cd344068ed2bd02e6e21ed754a2400dc0745b02007952c89467edd56159db", "stored_at": "2026-11-24T12:00:40+00:00"}
-/

public section

/--
Let $n \in \N \cup \{\infty\}$ be an [[Definition:Extended Natural Number|extended natural number]].
Let $(a_0, a_1, \ldots)$ be a [[Definition:Simple Continued Fraction|simple continued fraction]] in $\R$ of [[Definition:Length of Continued Fraction|length]] $n$.
Let $q_0, q_1, q_2, \ldots$ be its [[Definition:Denominators of Continued Fraction|denominators]].
Then for $0 \leq k \leq n$ we have $q_k > 0$.

Citation: {"source": "ProofWiki, \"Denominators of Simple Continued Fraction are Strictly Positive\"", "url": "https://proofwiki.org/wiki/Denominators_of_Simple_Continued_Fraction_are_Strictly_Positive", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_15184_413da74d3e : ∀ (n : ℕ∞) (c : ContFract ℝ), ((c : GenContFract ℝ).s.length' = n) → ∀ (k : ℕ), (k : ℕ∞) ≤ n → 0 < (c : GenContFract ℝ).dens k := by
  intro n c hlen k hk
  let g : GenContFract ℝ := c
  have hsimple (j : ℕ) {gp : GenContFract.Pair ℝ} (hgp : g.s.get? j = some gp) :
      gp.a = 1 := by
    exact c.val.property j gp.a (by rw [GenContFract.partNum_eq_s_a hgp])
  have hregular (j : ℕ) {gp : GenContFract.Pair ℝ} (hgp : g.s.get? j = some gp) :
      0 < gp.b := by
    exact c.property j gp.b (by rw [GenContFract.partDen_eq_s_b hgp])
  have hmain : ∀ k : ℕ, (k : ℕ∞) ≤ n → 0 < g.dens k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero =>
        intro _
        simp [g]
    | one =>
        intro hk
        have hlt : (0 : ℕ∞) < g.s.length' := by
          rw [hlen]
          exact lt_of_lt_of_le (by norm_num) hk
        obtain ⟨gp, hgp⟩ := (Stream'.Seq.lt_length'_iff).mp hlt
        have hgp : g.s.get? 0 = some gp := by simpa [Option.mem_def] using hgp
        rw [GenContFract.first_den_eq hgp]
        exact hregular 0 hgp
    | more m ihm ihm1 =>
        intro hk
        have hm : (m : ℕ∞) ≤ n :=
          le_trans (by exact_mod_cast (Nat.le_add_right m 2)) hk
        have hm1 : ((m + 1 : ℕ) : ℕ∞) ≤ n := by
          have hnat : m + 1 ≤ m + 2 := by omega
          exact le_trans (by exact_mod_cast hnat) hk
        have hlt : ((m + 1 : ℕ) : ℕ∞) < g.s.length' := by
          rw [hlen]
          exact lt_of_lt_of_le (by exact_mod_cast (Nat.lt_succ_self (m + 1))) hk
        obtain ⟨gp, hgp⟩ := (Stream'.Seq.lt_length'_iff).mp hlt
        have hgp : g.s.get? (m + 1) = some gp := by
          simpa [Option.mem_def] using hgp
        rw [GenContFract.dens_recurrence (n := m) hgp rfl rfl, hsimple (m + 1) hgp]
        exact add_pos (mul_pos (hregular (m + 1) hgp) (ihm1 hm1))
          (mul_pos (by norm_num) (ihm hm))
  exact hmain k hk
