module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Integers which are Sigma for 3 Integers\"", "url": "https://proofwiki.org/wiki/Integers_which_are_Sigma_for_3_Integers"}
Model: gpt-6-luna
Run ID: chunk-1124-064736-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-bw8flydj.lean"], "exit": 0}, "proof_sha256": "ce12d0b4259b37a02e72630f56d79f0e43e7f41dfe3c78f9e2c93626cfa2396e", "stored_at": "2026-11-24T13:00:25+00:00"}
-/

public section

/--
The [[Definition:Integer Sequence|sequence]] of [[Definition:Integer|integers]] which are [[Definition:Sigma Function|the $\sigma$ value]] of $3$ different [[Definition:Integer|integers]] begins:
:$24, 42, 48, 60, 84, 90, \ldots$
{{OEIS|A007372}}

Citation: {"source": "ProofWiki, \"Integers which are Sigma for 3 Integers\"", "url": "https://proofwiki.org/wiki/Integers_which_are_Sigma_for_3_Integers", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_13694_38a4f7c081 : let σ : ℕ → ℕ := fun n => (Nat.divisors n).sum id
  ∀ m : ℕ, m ≤ 90 →
    ((∃ a b c : ℕ,
        0 < a ∧ 0 < b ∧ 0 < c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        σ a = m ∧ σ b = m ∧ σ c = m ∧
        ∀ d : ℕ, 0 < d → σ d = m → d = a ∨ d = b ∨ d = c) ↔
      m = 24 ∨ m = 42 ∨ m = 48 ∨ m = 60 ∨ m = 84 ∨ m = 90) := by
  intro σ m hm
  have hle (n : ℕ) (hn : 0 < n) : n ≤ σ n := by
    have hmem : n ∈ Nat.divisors n := by
      simp [Nat.mem_divisors]
      exact Nat.ne_of_gt hn
    change n ≤ (Nat.divisors n).sum id
    simpa using (Finset.single_le_sum
      (s := Nat.divisors n) (f := id) (fun x hx => Nat.zero_le _) hmem)
  let T : Fin 91 → ℕ := fun n =>
    ([0, 1, 3, 4, 7, 6, 12, 8, 15, 13, 18, 12, 28, 14, 24, 24,
      31, 18, 39, 20, 42, 32, 36, 24, 60, 31, 42, 40, 56, 30, 72, 32,
      63, 48, 54, 48, 91, 38, 60, 56, 90, 42, 96, 44, 84, 78, 72, 48,
      124, 57, 93, 72, 98, 54, 120, 72, 120, 80, 90, 60, 168, 62, 96, 104,
      127, 84, 144, 68, 126, 96, 144, 72, 195, 74, 114, 124, 140, 96,
      168, 80, 186, 121, 126, 84, 224, 108, 132, 120, 180, 90, 234] : List ℕ).getD n.val 0
  have htable : ∀ n : Fin 91, σ n.val = T n := by
    intro n
    fin_cases n <;> decide
  let S : ℕ → Finset (Fin 91) := fun m =>
    Finset.univ.filter fun n => 0 < n.val ∧ T n = m
  let P : ℕ → Prop := fun m => (S m).card = 3
  have hfin : ∀ x : Fin 91,
      (P x.val ↔ x.val = 24 ∨ x.val = 42 ∨ x.val = 48 ∨ x.val = 60 ∨ x.val = 84 ∨ x.val = 90) := by
    intro x
    fin_cases x <;> decide
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc, hsa, hsb, hsc, huniq⟩
    have hbound (n : ℕ) (hn : 0 < n) (hs : σ n = m) : n ≤ 90 := by
      have := hle n hn
      omega
    let fa : Fin 91 := ⟨a, Nat.lt_succ_of_le (hbound a ha hsa)⟩
    let fb : Fin 91 := ⟨b, Nat.lt_succ_of_le (hbound b hb hsb)⟩
    let fc : Fin 91 := ⟨c, Nat.lt_succ_of_le (hbound c hc hsc)⟩
    have hta : T fa = m := by
      calc
        T fa = σ a := by simpa [fa] using (htable fa).symm
        _ = m := hsa
    have htb : T fb = m := by
      calc
        T fb = σ b := by simpa [fb] using (htable fb).symm
        _ = m := hsb
    have htc : T fc = m := by
      calc
        T fc = σ c := by simpa [fc] using (htable fc).symm
        _ = m := hsc
    have hS : S m = {fa, fb, fc} := by
      ext d
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hdt⟩
        have hds : σ d.val = m := (htable d).trans hdt
        rcases huniq d.val hd hds with h | h | h
        · left
          apply Fin.ext
          simpa [fa] using h
        · right
          left
          apply Fin.ext
          simpa [fb] using h
        · right
          right
          apply Fin.ext
          simpa [fc] using h
      · rintro (h | h | h)
        · subst d
          exact ⟨ha, by simpa [fa] using hta⟩
        · subst d
          exact ⟨hb, by simpa [fb] using htb⟩
        · subst d
          exact ⟨hc, by simpa [fc] using htc⟩
    have hfab : fa ≠ fb := by
      intro h
      apply hab
      exact congrArg Fin.val h
    have hfac : fa ≠ fc := by
      intro h
      apply hac
      exact congrArg Fin.val h
    have hfbc : fb ≠ fc := by
      intro h
      apply hbc
      exact congrArg Fin.val h
    have hP : P m := by
      dsimp [P]
      rw [hS]
      exact Finset.card_eq_three.mpr ⟨fa, fb, fc, hfab, hfac, hfbc, rfl⟩
    have hfinm := hfin ⟨m, by omega⟩
    exact hfinm.mp hP
  · intro hR
    have hfinm := hfin ⟨m, by omega⟩
    have hP : P m := hfinm.mpr hR
    have hthree := Finset.card_eq_three.mp hP
    rcases hthree with ⟨a, b, c, hab, hac, hbc, hS⟩
    have haS : a ∈ S m := by rw [hS]; simp
    have hbS : b ∈ S m := by rw [hS]; simp
    have hcS : c ∈ S m := by rw [hS]; simp
    have ha' : 0 < a.val ∧ T a = m := by simpa [S] using haS
    have hb' : 0 < b.val ∧ T b = m := by simpa [S] using hbS
    have hc' : 0 < c.val ∧ T c = m := by simpa [S] using hcS
    have hsa : σ a.val = m := (htable a).trans ha'.2
    have hsb : σ b.val = m := (htable b).trans hb'.2
    have hsc : σ c.val = m := (htable c).trans hc'.2
    have habv : a.val ≠ b.val := by intro h; apply hab; exact Fin.ext h
    have hacv : a.val ≠ c.val := by intro h; apply hac; exact Fin.ext h
    have hbcv : b.val ≠ c.val := by intro h; apply hbc; exact Fin.ext h
    refine ⟨a.val, b.val, c.val, ha'.1, hb'.1, hc'.1, habv, hacv, hbcv,
      hsa, hsb, hsc, ?_⟩
    intro d hd hsd
    have hbound (n : ℕ) (hn : 0 < n) (hs : σ n = m) : n ≤ 90 := by
      have := hle n hn
      omega
    let fd : Fin 91 := ⟨d, Nat.lt_succ_of_le (hbound d hd hsd)⟩
    have hfdT : T fd = m := by
      calc
        T fd = σ d := by simpa [fd] using (htable fd).symm
        _ = m := hsd
    have hfdS : fd ∈ S m := by simpa [S, fd, hd, hfdT]
    have hmem : fd = a ∨ fd = b ∨ fd = c := by
      rw [hS] at hfdS
      simpa using hfdS
    rcases hmem with h | h | h
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr (Or.inl (congrArg Fin.val h))
    · exact Or.inr (Or.inr (congrArg Fin.val h))
