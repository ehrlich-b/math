module

public import Mathlib

/-!
Source citation: {"license": "CC-BY-SA-4.0", "source": "ProofWiki, \"Union of Overlapping Convex Sets in Toset is Convex/Infinite Union\"", "url": "https://proofwiki.org/wiki/Union_of_Overlapping_Convex_Sets_in_Toset_is_Convex/Infinite_Union"}
Model: gpt-6-luna
Run ID: chunk-1124-100317-forge2
Checker receipt: {"axioms": ["propext", "Classical.choice", "Quot.sound"], "base_sha": "b608709b45f23ccda55703d572b0adb1fdec30fd", "checker": {"command": ["lake", "env", "lean", "recheck-o9nx3jnb.lean"], "exit": 0}, "proof_sha256": "538dbbc4a25e5d5e3904100a1dbc4ceea19b1ec762a760768a6549822237dfc1", "stored_at": "2026-11-24T16:01:07+00:00"}
-/

public section

/--
Let $\left({S, \preceq}\right)$ be a [[Definition:Totally Ordered Set|totally ordered set]].
Let $\mathcal A$ be a [[Definition:Set of Sets|set]] of [[Definition:Convex Set (Order Theory)|convex]] subsets of $S$.
For any $P, Q \in \mathcal A$, let there be elements $C_0, \dotsc, C_n \in \mathcal A$ such that:
:$C_0 = P$
:$C_n = Q$
:For $k = 0, \dots, n-1: C_k \cap C_{k+1} \ne \varnothing$
Then $\bigcup \mathcal A$ is [[Definition:Convex Set (Order Theory)|convex]] in $S$.

Citation: {"source": "ProofWiki, \"Union of Overlapping Convex Sets in Toset is Convex/Infinite Union\"", "url": "https://proofwiki.org/wiki/Union_of_Overlapping_Convex_Sets_in_Toset_is_Convex/Infinite_Union", "license": "CC-BY-SA-4.0"}
-/
theorem np1123_proofwiki_7093_989dba197e : ∀ {S : Type*} [LinearOrder S] (A : Set (Set S)),
  (∀ C : Set S, C ∈ A → ∀ ⦃x y z : S⦄, x ∈ C → z ∈ C → x ≤ y → y ≤ z → y ∈ C) →
  (∀ P : Set S, P ∈ A → ∀ Q : Set S, Q ∈ A →
    ∃ n : ℕ, ∃ C : ℕ → Set S,
      (∀ k, k ≤ n → C k ∈ A) ∧ C 0 = P ∧ C n = Q ∧
      (∀ k, k < n → ∃ x : S, x ∈ C k ∧ x ∈ C (k + 1))) →
  ∀ ⦃x y z : S⦄, x ∈ ⋃₀ A → z ∈ ⋃₀ A → x ≤ y → y ≤ z → y ∈ ⋃₀ A := by
  intro S inst A hconv hpath x y z hx hz hxy hyz
  have chain : ∀ n (C : ℕ → Set S),
      (∀ k, k ≤ n → C k ∈ A) →
      (∀ k, k < n → ∃ w : S, w ∈ C k ∧ w ∈ C (k + 1)) →
      ∀ ⦃a b t : S⦄, a ∈ C 0 → b ∈ C n →
        a ≤ t → t ≤ b → ∃ i, i ≤ n ∧ t ∈ C i := by
    intro n
    induction n with
    | zero =>
        intro C hmem hstep a b t ha hb hat htb
        refine ⟨0, Nat.le_refl _, ?_⟩
        exact hconv (C 0) (hmem 0 (by simp)) ha (by simpa using hb) hat htb
    | succ n ih =>
        intro C hmem hstep a b t ha hb hat htb
        obtain ⟨w, hwn, hwn'⟩ := hstep n (by simp)
        rcases le_total w t with hwt | htw
        · refine ⟨n + 1, by simp, ?_⟩
          exact hconv (C (n + 1)) (hmem (n + 1) (by simp)) hwn' hb hwt htb
        · obtain ⟨i, hi, hit⟩ :=
            ih C (fun k hk => hmem k (hk.trans (Nat.le_succ n)))
              (fun k hk => hstep k (Nat.lt_succ_of_lt hk)) ha hwn hat htw
          exact ⟨i, hi.trans (Nat.le_succ n), hit⟩
  obtain ⟨P, hP, hxP⟩ := Set.mem_sUnion.mp hx
  obtain ⟨Q, hQ, hzQ⟩ := Set.mem_sUnion.mp hz
  obtain ⟨n, C, hmem, hC0, hCn, hstep⟩ := hpath P hP Q hQ
  have hx0 : x ∈ C 0 := by simpa [hC0] using hxP
  have hzN : z ∈ C n := by rw [hCn]; exact hzQ
  obtain ⟨i, hi, hyi⟩ := chain n C hmem hstep hx0 hzN hxy hyz
  exact Set.mem_sUnion.mpr ⟨C i, hmem i hi, hyi⟩
